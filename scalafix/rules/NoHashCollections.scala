package fix

import scalafix.v1._
import scala.meta._

/** Flags the code that builds hash sets and maps, whose iteration order depends on the hash codes of
  * their elements: those of identifiers depend on their global ids, which differ from run to run.
  * The insertion-ordered collections (`ListSet`, `VectorMap`, `LinkedHashSet`, `LinkedHashMap`) or
  * sorted ones iterate in the same order in each run. */
class NoHashCollections extends SemanticRule("NoHashCollections") {

  // the companions that build hash sets and maps, as `Set(...)`, `Map.empty` or `.to(Set)`
  private val companions = SymbolMatcher.exact(
    "scala/Predef.Set.", "scala/Predef.Map.",
    "scala/package.Set.", "scala/package.Map.",
    "scala/collection/Set.", "scala/collection/Map.",
    "scala/collection/immutable/Set.", "scala/collection/immutable/Map.",
    "scala/collection/immutable/HashSet.", "scala/collection/immutable/HashMap.",
    "scala/collection/mutable/Set.", "scala/collection/mutable/Map.",
    "scala/collection/mutable/HashSet.", "scala/collection/mutable/HashMap.",
    "scala/collection/concurrent/TrieMap.",
  )

  // the classes of hash sets and maps, as `new java.util.HashMap`
  private val classes = SymbolMatcher.exact(
    "scala/collection/immutable/HashSet#", "scala/collection/immutable/HashMap#",
    "scala/collection/mutable/HashSet#", "scala/collection/mutable/HashMap#",
    "scala/collection/concurrent/TrieMap#",
    "java/util/HashSet#", "java/util/HashMap#", "java/util/IdentityHashMap#", "java/util/WeakHashMap#",
    "java/util/concurrent/ConcurrentHashMap#",
  )

  // the operations that build hash sets and maps from other collections
  private val operations = Set("toSet", "toMap", "groupBy", "groupMap", "groupMapReduce")

  // The key sets of maps, even ordered ones, build hash sets when they are transformed, as with
  // `m.keySet ++ s`, `m.keys.map(f)` or `m.keySet.filter(p)`: only the operations that read them in
  // order are allowed, the others go through `orderedKeySet`
  private val keySets = Set("keySet", "keys")
  private val reads = Set(
    "iterator", "foreach", "toSeq", "toList", "toVector", "toIndexedSeq", "toArray", "toBuffer",
    "contains", "apply", "subsetOf", "exists", "forall", "find", "count", "size", "knownSize",
    "isEmpty", "nonEmpty", "head", "headOption", "mkString", "max", "min", "maxBy", "minBy", "sum",
    "toOrderedSet")

  private def readInOrder(t: Term.Select): Boolean = t.parent match {
    case Some(Term.Select(_, op)) => reads(op.value)
    case Some(Term.ApplyInfix.After_4_6_0(lhs, op, _, _)) if lhs eq t => reads(op.value)
    case Some(_: Enumerator.Generator) => true
    case _ => false
  }

  override def fix(implicit doc: SemanticDocument): Patch =
    doc.tree.collect {
      case Term.New(Init.After_4_6_0(tpe, _, _)) if classes.matches(tpe.symbol) =>
        Patch.lint(Diagnostic("class", s"`new ${tpe.syntax}` builds a hash collection", tpe.pos))
      case t: Term.Name if companions.matches(t.symbol) =>
        Patch.lint(Diagnostic("companion", s"`${t.value}` builds a hash collection", t.pos))
      case t @ Term.Select(_, name) if keySets(name.value) && name.symbol.owner.value.startsWith("scala/collection/") && !readInOrder(t) =>
        Patch.lint(Diagnostic("keys", s"`${name.value}` builds hash sets when it is transformed", name.pos))
      case t @ Term.Select(_, name) if operations(name.value) && name.symbol.owner.value.startsWith("scala/collection/") =>
        Patch.lint(Diagnostic("operation", s"`${name.value}` builds a hash collection", name.pos))
    }.asPatch
}
