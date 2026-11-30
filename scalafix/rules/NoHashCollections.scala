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

  override def fix(implicit doc: SemanticDocument): Patch =
    doc.tree.collect {
      case Term.New(Init.After_4_6_0(tpe, _, _)) if classes.matches(tpe.symbol) =>
        Patch.lint(Diagnostic("class", s"`new ${tpe.syntax}` builds a hash collection", tpe.pos))
      case t: Term.Name if companions.matches(t.symbol) =>
        Patch.lint(Diagnostic("companion", s"`${t.value}` builds a hash collection", t.pos))
      case t @ Term.Select(_, name) if operations(name.value) && name.symbol.owner.value.startsWith("scala/collection/") =>
        Patch.lint(Diagnostic("operation", s"`${name.value}` builds a hash collection", name.pos))
    }.asPatch
}
