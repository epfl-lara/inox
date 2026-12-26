/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package semantics

/** Writes a [[Spec]] as Lean 4: one closed file, with an inductive type per datatype and a
  * definition per function, for proofs about the semantics. It uses core Lean only.
  *
  * Every definition is total. A function that quantifies over values is defined as written, with
  * classical decidability, so the definitions are noncomputable. Functions that call each other
  * form a `mutual` block, and Lean has to see that they terminate: `measures` gives the measure
  * of a function where Lean doesn't find one.
  *
  * A function that quantifies and is defined in terms of itself has no such measure, unless
  * `measures` gives one, as for a recursion on a depth. For the others, the file
  * declares an `Oracle` that gives these functions, and those of `assumed`, and the functions
  * that depend on them take the oracle as their first parameter. `Oracle.Sound` states that the
  * oracle satisfies their definitions.
  */
object LeanBackend {
  import Spec._

  private val keywords = Set(
    "abbrev", "at", "axiom", "by", "class", "def", "deriving", "do", "else", "end", "example",
    "export", "extends", "from", "fun", "have", "if", "import", "in", "inductive", "infix",
    "instance", "let", "local", "macro", "match", "mutual", "namespace", "notation", "of", "open",
    "private", "protected", "section", "set_option", "show", "structure", "syntax", "then",
    "theorem", "universe", "variable", "where", "with", "Type", "Prop", "Sort", "nomatch",
    "return", "for", "unless", "try", "catch", "finally", "mut", "using", "calc", "suffices",
    "obtain", "this", "termination_by", "decreasing_by", "partial", "unsafe", "opaque", "nofun")

  /** A variable, field or function name as a Lean identifier. */
  private def name(n: String): String = {
    val s = n.replace('-', '_')
    if (keywords(s)) s + "_" else s
  }

  /** The Lean names of the datatypes whose names Lean reserves. */
  private def typeName(n: String): String = n match {
    case "Type" => "Ty"
    case "Sort" => "ADTSort"
    case "Prop" => "Proposition"
    case _ => n
  }

  /** `List` and `Option`, when the semantics declares them as Lean does, are Lean's own. */
  private def isLeanList(dt: Datatype): Boolean = dt match {
    case Datatype("List", Seq(t), Seq(
      Constructor("Nil", Seq()),
      Constructor("Cons", Seq((_, Type.Param(a)), (_, Type.Named("List", Seq(Type.Param(b)))))))) =>
      a == t && b == t
    case _ => false
  }

  private def isLeanOption(dt: Datatype): Boolean = dt match {
    case Datatype("Option", Seq(t), Seq(
      Constructor("None", Seq()), Constructor("Some", Seq((_, Type.Param(a)))))) => a == t
    case _ => false
  }

  private def tpe(t: Type, atom: Boolean = false): String = t match {
    case Type.Named("Bool", Seq()) => "Bool"
    case Type.Named(n, Seq()) => typeName(n)
    case Type.Named(n, args) =>
      val s = args.map(tpe(_, atom = true)).mkString(s"${typeName(n)} ", " ", "")
      if (atom) s"($s)" else s
    case Type.Param(p) => p
  }

  private def params(t: Type): Seq[String] = t match {
    case Type.Named(_, args) => args.flatMap(params)
    case Type.Param(p) => Seq(p)
  }

  private def named(t: Type): Set[String] = t match {
    case Type.Named(n, args) => args.flatMap(named).toSet + n
    case Type.Param(_) => Set()
  }

  /** The strongly connected components of a graph, each after those it depends on, and otherwise
    * in the order of `nodes`. */
  private def components[A](nodes: Seq[A], deps: A => Seq[A]): Seq[Seq[A]] = {
    var index = 0
    val indices = scala.collection.mutable.Map[A, Int]()
    val low = scala.collection.mutable.Map[A, Int]()
    val stack = scala.collection.mutable.Stack[A]()
    val onStack = scala.collection.mutable.Set[A]()
    val res = Seq.newBuilder[Seq[A]]
    val order = nodes.zipWithIndex.toMap
    // an explicit stack: the call graph of the semantics is deep
    def visit(root: A): Unit = {
      val work = scala.collection.mutable.Stack[(A, Iterator[A])]()
      def enter(v: A): Unit = {
        indices(v) = index; low(v) = index; index += 1
        stack.push(v); onStack += v
        work.push((v, deps(v).filter(order.contains).iterator))
      }
      enter(root)
      while (work.nonEmpty) {
        val (v, it) = work.top
        if (it.hasNext) {
          val w = it.next()
          if (!indices.contains(w)) enter(w)
          else if (onStack(w)) low(v) = low(v) min indices(w)
        } else {
          work.pop()
          if (work.nonEmpty) { val (u, _) = work.top; low(u) = low(u) min low(v) }
          if (low(v) == indices(v)) {
            val comp = Seq.newBuilder[A]
            var w = stack.pop(); onStack -= w; comp += w
            while (w != v) { w = stack.pop(); onStack -= w; comp += w }
            res += comp.result().sortBy(order)
          }
        }
      }
    }
    for (n <- nodes if !indices.contains(n)) visit(n)
    res.result()
  }

  private def ind(n: Int) = "  " * n

  /** The `termination_by` and `decreasing_by` clauses of the functions of Inox's semantics for
    * which Lean needs them. */
  val measures: Map[String, String] = {
    val evalRank = Seq("eval" -> ("sizeOf e", 0), "eval-int" -> ("sizeOf e", 1), "eval-bool" -> ("sizeOf e", 1),
      "eval-bag" -> ("sizeOf e", 1), "eval-set" -> ("sizeOf e", 1), "eval-rm" -> ("sizeOf e", 1),
      "eval-string" -> ("sizeOf e", 1), "eval-list" -> ("sizeOf es", 0), "eval-or" -> ("sizeOf es", 0),
      "eval-and" -> ("sizeOf es", 0), "eval-map-entries" -> ("sizeOf es", 0),
      "eval-bag-entries" -> ("sizeOf es", 0), "call" -> ("0", 0), "apply" -> ("0", 0), "construct" -> ("0", 1))
    evalRank.map { case (f, (size, rank)) => f -> s"termination_by (fuel.toNat, $size, $rank)" }.toMap ++ Map(
      // matching types unfolds the type parameters bound in their environments
      "pair-expr" -> "termination_by (sizeOf tys1 + sizeOf tys2, sizeOf e, 4)\ndecreasing_by all_goals pair_decreasing",
      "pair-exprs" -> "termination_by (sizeOf tys1 + sizeOf tys2, sizeOf es, 4)\ndecreasing_by all_goals pair_decreasing",
      "pair-entries" -> "termination_by (sizeOf tys1 + sizeOf tys2, sizeOf es, 4)\ndecreasing_by all_goals pair_decreasing",
      "pair-params" -> "termination_by (sizeOf tys1 + sizeOf tys2, sizeOf ps, 4)\ndecreasing_by all_goals pair_decreasing",
      "pair-types" -> "termination_by (sizeOf tys1 + sizeOf tys2, sizeOf ts, 4)\ndecreasing_by all_goals pair_decreasing",
      "pair-type" -> "termination_by (sizeOf tys1 + sizeOf tys2, sizeOf t, 2)\ndecreasing_by all_goals pair_decreasing",
      "pair-shape" -> "termination_by (sizeOf tys1 + sizeOf tys2, sizeOf t, 1)\ndecreasing_by all_goals pair_decreasing",
      "pair-unfold-left" -> "termination_by (sizeOf bs + sizeOf tys2, sizeOf t, 0)\ndecreasing_by all_goals pair_decreasing",
      "pair-unfold-right" -> "termination_by (sizeOf tys1 + sizeOf bs, sizeOf t, 0)\ndecreasing_by all_goals pair_decreasing",
      "pair-bound-left" -> "termination_by (sizeOf bs + sizeOf tys2, sizeOf t, 0)\ndecreasing_by all_goals pair_decreasing",
      "pair-bound-right" -> "termination_by (sizeOf tenv + sizeOf bs, 0, 0)\ndecreasing_by all_goals pair_decreasing",
      "same-upto" -> "termination_by (n.toNat, sizeOf a + sizeOf b, 0)",
      "all-same-upto" -> "termination_by (n.toNat, sizeOf xs + sizeOf ys, 0)",
      "same-member" -> "termination_by (n.toNat, sizeOf xs + sizeOf v, 0)",
      "same-subset" -> "termination_by (n.toNat, sizeOf xs + sizeOf ys, 0)",
      "same-counts" -> "termination_by (n.toNat, sizeOf seen + sizeOf xs + sizeOf ys, sizeOf xs)\ndecreasing_by all_goals (simp_wf; simp only [Prod.lex_def, true_and, Nat.lt_irrefl, false_or]; omega)",
      "same-element" -> "termination_by (n.toNat, sizeOf seen + sizeOf x, 0)",
      "same-key" -> "termination_by (n.toNat, sizeOf seen + sizeOf k, 0)",
      "same-count" -> "termination_by (n.toNat, sizeOf ys + sizeOf v, 0)",
      "same-entries-of" -> "termination_by (n.toNat, sizeOf seen + sizeOf xs + sizeOf ys + sizeOf e, sizeOf xs)\ndecreasing_by all_goals (simp_wf; simp only [Prod.lex_def, true_and, Nat.lt_irrefl, false_or]; omega)",
      "same-entry" -> "termination_by (n.toNat, sizeOf ys + sizeOf e + sizeOf k + sizeOf v, 0)",
      "equiv-value" -> "termination_by (sizeOf v + sizeOf w, 0, 0)",
      "equiv-values" -> "termination_by (sizeOf vs + sizeOf ws, 0, 0)",
      "equiv-bag" -> "termination_by (sizeOf xs + sizeOf ys, 0, 0)",
      "equiv-map" -> "termination_by (sizeOf xs + sizeOf ys, 0, 0)",
      "equiv-captures" -> "termination_by (sizeOf vars1 + sizeOf vars2, 2, sizeOf pairs)",
      "equiv-lookup" -> "termination_by (sizeOf vars1 + sizeOf vars2, 1, 0)",
      "equiv-found" -> "termination_by (sizeOf v + sizeOf vars2, 0, 0)",
      "gcd" -> "termination_by b.natAbs\ndecreasing_by\n  have := Int.emod_nonneg a _h\n  have := Int.emod_lt a _h\n  omega",
      "pow2" -> "termination_by n.toNat\ndecreasing_by omega",
      "bitlen" -> "termination_by n.toNat\ndecreasing_by omega",
      "bit-and" -> "termination_by a.toNat\ndecreasing_by omega",
      "bit-or" -> "termination_by a.toNat\ndecreasing_by omega",
      "bit-xor" -> "termination_by a.toNat\ndecreasing_by omega",
      "isqrt-from" -> "termination_by x.toNat\ndecreasing_by omega",
      "eq-sorts-iter" -> "termination_by k.toNat\ndecreasing_by omega",
      "iter-depths" -> "termination_by k.toNat\ndecreasing_by omega",
      // counting the values of a type unfolds its sorts at most `k` times
      "count-upto" -> "termination_by (k.toNat, 2, sizeOf t)",
      "count-product" -> "termination_by (k.toNat, 2, sizeOf ts)",
      "count-ctors" -> "termination_by (k.toNat, 1, sizeOf xs)\ndecreasing_by all_goals (simp_wf; first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.right; simp; omega))",
      "pow-upto" -> "termination_by e.toNat\ndecreasing_by omega",
      "fo-sorts-iter" -> "termination_by k.toNat\ndecreasing_by omega",
      "comparable-sorts-iter" -> "termination_by k.toNat\ndecreasing_by omega",
      "value-checks" -> "termination_by (sizeOf v, sizeOf t)",
      "values-check" -> "termination_by (sizeOf vs, 0)",
      "all-check" -> "termination_by (sizeOf vs, 0)",
      "bag-check" -> "termination_by (sizeOf xs, 0)",
      "map-check" -> "termination_by (sizeOf xs, 0)",
      "captured-typed" -> "termination_by (sizeOf bs, 0)")
  }

  /** The functions of Inox's semantics whose termination Lean isn't shown yet: the oracle gives
    * them too, as the solutions of their equations. */
  val assumed: Set[String] = Set(
    "value-eq", "same-entries", "map-get", "sub-bag", "bag-get", "subset", "set-contains", "values-eq",
    "resolve", "resolve-params", "resolve-all",
    "has-type", "params-have-types", "sigma-has-type", "map-has-type", "bag-has-type", "all-have-type", "have-types",
    "typed-at", "params-typed-at", "sigma-typed-at", "map-typed-at", "bag-typed-at", "all-typed-at", "have-types-at")

  /** The functions of the oracle that answer questions of types and truth. Their definitions are
    * equations that may have no solution, or several: a closure that applies its argument to
    * itself makes a proposition that holds exactly when it doesn't. `Oracle.Sound` states their
    * equations for the well-founded questions only (`Oracle.WF`): those whose definitions
    * determine their answers, through the answers of the questions that they consult, as far as
    * these matter, and so on in finitely many steps. */
  val questions: Set[String] = Set(
    "has-type", "params-have-types", "sigma-has-type", "map-has-type", "bag-has-type", "all-have-type", "have-types",
    "holds", "invariant-holds", "function-has-type", "pi-has-type", "function-terminates", "pi-terminates",
    "congruent", "prop-holds", "prop-fails", "fails", "ext-equal", "assumption-holds", "assumption-fails")

  private class Writer(spec: Spec, measures: Map[String, String], assumed: Set[String], questionNames: Set[String]) {
    /** The functions that quantify and are defined in terms of themselves, without a measure, and
      * the questions: an oracle gives them. A call to a function that the oracle gives anyway is no
      * recursion. */
    val oracle: Set[String] = {
      val oracleGiven = assumed ++ declared ++ questionNames.filter(spec.functionsByName.contains)
      val groups = components[Function](spec.functions,
        f => calls(f).filterNot(oracleGiven).flatMap(spec.functionsByName.get))
      val recursive = groups.filter(g => g.size > 1 || calls(g.head).contains(g.head.name)).flatten.map(_.name).toSet
      // a recursive function that quantifies, of a measure, is defined (its quantifiers by
      // classical choice): Lean sees that it terminates
      ((spec.noncomputable & recursive) -- measures.keySet) ++ oracleGiven
    }

    /** The parameters of the semantics: the functions that it declares without defining them. The
      * oracle gives them too, and `Oracle.Sound` states nothing of them. */
    def declared: Set[String] = spec.functions.filter(_.body == Body.Abstract).map(_.name).toSet

    /** The functions that depend on the oracle, which they take as their first parameter. */
    val relative: Set[String] = {
      var res = Set[String]()
      var changed = true
      while (changed) {
        changed = false
        for (f <- spec.functions if !oracle(f.name) && !res(f.name) && calls(f).exists(g => oracle(g) || res(g))) {
          res += f.name; changed = true
        }
      }
      res
    }

    /** The questions: the functions of the oracle that `questionNames` names. */
    val questions: Set[String] = questionNames.filter(oracle)

    /** The functions outside the oracle that ask questions, directly or through each other. */
    val asking: Set[String] = {
      var res = Set[String]()
      var changed = true
      while (changed) {
        changed = false
        for (f <- spec.functions if !oracle(f.name) && !res(f.name) && liveCalls(f).exists(g => questions(g) || res(g))) {
          res += f.name; changed = true
        }
      }
      res
    }

    // The other functions of the oracle, and so evaluation, must ask no question: the questions
    // that a question asks are those of its own definition.
    for (f <- spec.functions if oracle(f.name) && !questions(f.name); g <- liveCalls(f) if questions(g) || asking(g))
      throw SpecError(s"${f.name} asks the question ${g}, but isn't a question")

    private val builtinLists = spec.datatypes.filter(isLeanList).map(_.name).toSet
    private val builtinOptions = spec.datatypes.filter(isLeanOption).map(_.name).toSet

    /** The constructors of `Result` other than `Ok`, with their numbers of fields, which `let!`
      * propagates. */
    private val outcomes: Seq[(String, Int)] =
      spec.datatypes.find(_.name == resultType).toSeq.flatMap(_.ctors.drop(1).map(c => (c.name, c.fields.size)))

    private def ctor(c: String): String = {
      val (dt, _) = spec.constructors.getOrElse(c, throw SpecError(s"no constructor $c"))
      if (builtinLists(dt.name)) (if (c == "Nil") "List.nil" else "List.cons")
      else if (builtinOptions(dt.name)) (if (c == "None") "Option.none" else "Option.some")
      else s"${typeName(dt.name)}.$c"
    }

    def datatype(dt: Datatype): String = {
      val tps = dt.tparams.map(t => s" ($t : Type)").mkString
      val self = (typeName(dt.name) +: dt.tparams).mkString(" ")
      val b = new StringBuilder
      b ++= s"inductive ${typeName(dt.name)}$tps : Type where\n"
      for (c <- dt.ctors) {
        val fields = c.fields.map { case (f, t) => s" (${name(f)} : ${tpe(t)})" }.mkString
        b ++= s"  | ${c.name}$fields : $self\n"
      }
      b.result()
    }

    private def pattern(p: Pattern): String = p match {
      case Pattern.Wildcard => "_"
      case Pattern.Bind(x) => name(x)
      case Pattern.BoolLit(v) => v.toString
      case Pattern.Ctor(c, Seq()) => ctor(c)
      case Pattern.Ctor(c, args) => args.map(pattern).mkString(s"(${ctor(c)} ", " ", ")")
    }

    /** A Boolean term as a proposition, for the condition of an `if`: a comparison stays one, so
      * that it is a hypothesis of each branch that arithmetic can use. */
    private def prop(t: Term, d: Int): String = t match {
      case Term.Builtin("<", Seq(a, b)) => s"${term(a, d)} < ${term(b, d)}"
      case Term.Builtin("<=", Seq(a, b)) => s"${term(a, d)} ≤ ${term(b, d)}"
      case Term.Builtin("=", Seq(a, b)) => s"${term(a, d)} = ${term(b, d)}"
      case Term.Builtin("not", Seq(a)) => s"¬ (${prop(a, d)})"
      case Term.Builtin("and", Seq(a, b)) => s"(${prop(a, d)}) ∧ (${prop(b, d)})"
      case Term.Builtin("or", Seq(a, b)) => s"(${prop(a, d)}) ∨ (${prop(b, d)})"
      case _ => s"${term(t, d)} = true"
    }

    private def term(t: Term, d: Int): String = t match {
      case Term.Var(x) => name(x)
      case Term.IntLit(v) => s"($v : Int)"
      case Term.BoolLit(v) => v.toString
      case Term.Ctor(c, Seq()) => ctor(c)
      case Term.Ctor(c, args) => args.map(term(_, d)).mkString(s"(${ctor(c)} ", " ", ")")
      case Term.Call(f, args) if withAnswers && questions(f) =>
        (s"Question.${name(f)}" +: args.map(term(_, d))).mkString("(qa (", " ", "))")
      case Term.Call(f, args) if withAnswers && asking(f) && !guardOff(f, args) =>
        (s"${name(f)}_with" +: (Seq("O", "qa") ++ args.map(term(_, d)))).mkString("(", " ", ")")
      case Term.Call(f, args) =>
        val head = if (oracle(f)) s"O.${name(f)}" else name(f)
        val all = (if (relative(f)) Seq("O") else Seq()) ++ args.map(term(_, d))
        if (all.isEmpty) head else all.mkString(s"($head ", " ", ")")
      case Term.Builtin("transparent", Seq(Term.Call(f, args))) if withAnswers && questions(f) =>
        (s"O.rhs_${name(f)}" +: ("qa" +: args.map(term(_, d)))).mkString("(", " ", ")")
      case Term.Builtin("transparent", Seq(a)) => term(a, d)
      case Term.Builtin("not", Seq(a)) => s"(!${term(a, d)})"
      case Term.Builtin(op, Seq(a, b)) =>
        val (x, y) = (term(a, d), term(b, d))
        op match {
          case "div" => s"($x / $y)"
          case "mod" => s"($x % $y)"
          case "and" => s"($x && $y)"
          case "or" => s"($x || $y)"
          case "=" => s"(decide ($x = $y))"
          case "<" => s"(decide ($x < $y))"
          case "<=" => s"(decide ($x ≤ $y))"
          case _ => s"($x $op $y)"
        }
      case Term.Builtin(op, _) => throw SpecError(s"arity of $op")
      case Term.Let(bs, body) if bs.isEmpty => term(body, d)
      case Term.Let(bs, body) =>
        val (x, v) = bs.head
        s"(let ${name(x)} := ${term(v, d + 1)}\n${ind(d)}${term(Term.Let(bs.tail, body), d)})"
      case Term.LetBang(bs, body) if bs.isEmpty => term(body, d)
      case Term.LetBang(bs, body) =>
        val ((x, v), rest) = (bs.head, bs.tail)
        s"(match ${term(v, d + 1)} with\n" +
        s"${ind(d)}| Result.Ok ${name(x)} =>\n${ind(d + 1)}${term(Term.LetBang(rest, body), d + 1)}\n" +
        outcomes.map { case (c, n) =>
          val fields = (0 until n).map(i => s" r$i").mkString
          s"${ind(d)}| Result.$c$fields => Result.$c$fields"
        }.mkString("\n") + ")"
      case Term.If(c, a, b) =>
        s"(if _h : ${prop(c, d + 1)} then\n${ind(d + 1)}${term(a, d + 1)}\n" +
        s"${ind(d)}else\n${ind(d + 1)}${term(b, d + 1)})"
      case Term.Quant(forall, binders, body) =>
        val bs = binders.map { case (x, t) => s"(${name(x)} : ${tpe(t)})" }.mkString(" ")
        s"(decide (${if (forall) "∀" else "∃"} $bs, ${term(body, d + 1)} = true))"
      case Term.Match(s, cases) =>
        val cs = cases.map { case (p, b) => s"${ind(d)}| ${pattern(p)} =>\n${ind(d + 1)}${term(b, d + 1)}" }
        // a case that reads a question through needs the scrutinee's value to show that it ends
        val h = if (withAnswers && cases.exists(c => transparent(c._2))) "hm : " else ""
        s"(match $h${term(s, d + 1)} with\n${cs.mkString("\n")})"
    }

    /** Whether the definition of the question `f` reads a question through. */
    private def readsThrough(f: Function): Boolean = f.body match {
      case Body.Cases(_, cs) => cs.exists(c => transparent(c._2))
      case Body.Term(t) => transparent(t)
      case Body.Abstract => false
    }

    private def readsThrough: Boolean = questionFunctions.exists(readsThrough)

    /** Whether `t` reads a question through (`transparent`). */
    private def transparent(t: Term): Boolean = t match {
      case Term.Builtin("transparent", _) => true
      case Term.Call(_, args) => args.exists(transparent)
      case Term.Ctor(_, args) => args.exists(transparent)
      case Term.Builtin(_, args) => args.exists(transparent)
      case Term.Let(bs, b) => bs.exists(b => transparent(b._2)) || transparent(b)
      case Term.LetBang(bs, b) => bs.exists(b => transparent(b._2)) || transparent(b)
      case Term.If(c, a, b) => transparent(c) || transparent(a) || transparent(b)
      case Term.Match(sc, cs) => transparent(sc) || cs.exists(c => transparent(c._2))
      case Term.Quant(_, _, b) => transparent(b)
      case _ => false
    }

    /** Whether `t` asks a question. */
    private def asks(t: Term): Boolean = t match {
      case Term.Call(g, args) => (!guardOff(g, args) && (questions(g) || asking(g))) || args.exists(asks)
      case Term.Ctor(_, args) => args.exists(asks)
      case Term.Builtin(_, args) => args.exists(asks)
      case Term.Let(bs, b) => bs.exists(b => asks(b._2)) || asks(b)
      case Term.LetBang(bs, b) => bs.exists(b => asks(b._2)) || asks(b)
      case Term.If(c, a, b) => asks(c) || asks(a) || asks(b)
      case Term.Match(sc, cs) => asks(sc) || cs.exists(c => asks(c._2))
      case Term.Quant(_, _, b) => asks(b)
      case _ => false
    }

    /** Whether calls to questions render as the answers `a` gives them, rather than the oracle's. */
    private var withAnswers = false

    private def answered[A](body: => A): A = {
      withAnswers = true
      try body finally withAnswers = false
    }

    /** A function outside the oracle that asks questions, with the answers `qa` instead. */
    def withFunction(f: Function): String = answered {
      val ps = f.params.map { case (x, t) => s" (${name(x)} : ${tpe(t)})" }.mkString
      s"def ${name(f.name)}_with (O : Oracle) (qa : Question → Bool)$ps : ${tpe(f.result)} :=\n" + body(f, 1) +
      measures.get(f.name).map(m => m.linesIterator.map(l => s"$l\n").mkString).getOrElse("")
    }

    def askingCalls(f: Function): Seq[String] = liveCalls(f).filter(asking)

    private def questionFunctions: Seq[Function] = oracleFunctions.filter(f => questions(f.name))

    /** A question of the oracle, as a value. */
    def questionType: String = {
      val b = new StringBuilder
      b ++= "/-- A question of types or truth that the oracle answers, with its arguments. -/\n"
      b ++= "inductive Question : Type where\n"
      for (f <- questionFunctions) {
        val fields = f.params.map { case (x, t) => s" (${name(x)} : ${tpe(t)})" }.mkString
        b ++= s"  | ${name(f.name)}$fields : Question\n"
      }
      b.result()
    }

    /** The oracle's answers to the questions, their definitions from other answers, and the
      * questions that their definitions determine. */
    def oracleDet: String = {
      val b = new StringBuilder
      b ++= "/-- The oracle's answer to a question. -/\n"
      b ++= "def Oracle.answer (O : Oracle) : Question → Bool\n"
      for (f <- questionFunctions) {
        val args = f.params.map(p => " " + name(p._1)).mkString
        b ++= s"  | Question.${name(f.name)}$args => O.${name(f.name)}$args\n"
      }
      if (readsThrough) {
        b ++= "\n/-- A type bound in an environment is smaller than the environment. -/\n"
        b ++= "theorem lookup_type_sizeOf : ∀ {tys : List TypeBinding} {x a : Id} {u : Ty} {uenv : List TypeBinding},\n"
        b ++= "    lookup_type tys x = Option.some (TypeBinding.TypeBinding a u uenv) →\n"
        b ++= "      sizeOf u + sizeOf uenv < sizeOf tys\n"
        b ++= "  | [], _, _, _, _, h => by simp [lookup_type] at h\n"
        b ++= "  | TypeBinding.TypeBinding y t tenv :: rest, x, a, u, uenv, h => by\n"
        b ++= "    simp only [lookup_type] at h\n"
        b ++= "    split at h\n"
        b ++= "    · simp only [Option.some.injEq, TypeBinding.TypeBinding.injEq] at h\n"
        b ++= "      obtain ⟨-, rfl, rfl⟩ := h\n"
        b ++= "      simp\n"
        b ++= "      omega\n"
        b ++= "    · have := lookup_type_sizeOf h\n"
        b ++= "      simp\n"
        b ++= "      omega\n"
        b ++= "\ntheorem env_types_sizeOf (env : Env) : sizeOf (env_types env) < sizeOf env := by\n"
        b ++= "  cases env; simp [env_types]; omega\n"
        answered {
          for (f <- questionFunctions if readsThrough(f)) {
            val ps = f.params.map { case (x, t) => s" (${name(x)} : ${tpe(t)})" }.mkString
            val env = f.params.collectFirst { case (x, Type.Named("Env", _)) => name(x) }.get
            val ty = f.body match { case Body.Cases(x, _) => name(x); case _ => throw SpecError(s"${f.name} reads through, not by cases") }
            b ++= s"\n/-- The definition of `${name(f.name)}`, which reads a type parameter bound in the environment\n"
            b ++= "through, as the definition of the question about the type it stands for. -/\n"
            b ++= s"def Oracle.rhs_${name(f.name)} (O : Oracle) (qa : Question → Bool)$ps : ${tpe(f.result)} :=\n"
            b ++= body(f, 1)
            b ++= s"termination_by sizeOf $env + sizeOf $ty\n"
            b ++= "decreasing_by\n"
            b ++= "  have h1 := lookup_type_sizeOf hm\n"
            b ++= s"  have h2 := env_types_sizeOf $env\n"
            b ++= "  simp only [Env.Env.sizeOf_spec, Ty.TypeParameter.sizeOf_spec, List.nil.sizeOf_spec]\n"
            b ++= "  omega\n"
          }
        }
      }
      b ++= "\n/-- The answer that the definition of a question gives where the questions it asks have the\n"
      b ++= "answers `qa`, and evaluation is that of the oracle, which asks no question. -/\n"
      b ++= "def Oracle.rhsWith (O : Oracle) (qa : Question → Bool) (q : Question) : Bool :=\n"
      b ++= "  match q with\n"
      answered {
        for (f <- questionFunctions) {
          val args = f.params.map(p => " " + name(p._1)).mkString
          b ++= s"  | Question.${name(f.name)}$args =>\n${body(f, 2)}"
        }
      }
      for (f <- questionFunctions if readsThrough(f)) {
        val ps = f.params.map { case (x, t) => s" (${name(x)} : ${tpe(t)})" }.mkString
        val args = f.params.map(p => " " + name(p._1)).mkString
        b ++= s"\ntheorem Oracle.rhs_${name(f.name)}_eq (O : Oracle) (qa : Question → Bool)$ps :\n"
        b ++= s"    O.rhs_${name(f.name)} qa$args = O.rhsWith qa (Question.${name(f.name)}$args) := by\n"
        b ++= s"  rw [Oracle.rhs_${name(f.name)}.eq_def]; rfl\n"
      }
      b ++= "\n/-- `O.detStep D q β`: the definition of `q` gives `β` whatever the answers of the questions\n"
      b ++= "that `D` doesn't answer, where the others have the answers that `D` gives them. -/\n"
      b ++= "def Oracle.detStep (O : Oracle) (D : Question → Bool → Prop) (q : Question) (β : Bool) : Prop :=\n"
      b ++= "  ∀ qa : Question → Bool, (∀ r γ, D r γ → qa r = γ) → O.rhsWith qa q = β\n"
      b ++= "\n/-- `O.Det q β`: the definition of `q` determines its answer `β`, in finitely many steps, each\n"
      b ++= "of which consults the answers that earlier steps determined, possibly infinitely many. It is\n"
      b ++= "the least relation closed under these steps. -/\n"
      b ++= "def Oracle.Det (O : Oracle) (q : Question) (β : Bool) : Prop :=\n"
      b ++= "  ∀ D : Question → Bool → Prop,\n"
      b ++= "    (∀ q β, (∃ E : Question → Bool → Prop, (∀ r γ, E r γ → D r γ) ∧\n"
      b ++= "      (∀ r γ γ', E r γ → E r γ' → γ = γ') ∧ O.detStep E q β) → D q β) →\n"
      b ++= "    D q β\n"
      b ++= "\n/-- A question is well-founded when its definition determines its answer. -/\n"
      b ++= "def Oracle.WF (O : Oracle) (q : Question) : Prop := ∃ β, O.Det q β\n"
      b.result()
    }

    /** Whether the call of `g` to `args` passes `false` to its parameter `guarded`, if it has one:
      * a guarded function asks questions only where it is guarded, so that such a call asks none. */
    def guardOff(g: String, args: Seq[Term]): Boolean =
      spec.functionsByName.get(g).exists { fd =>
        val i = fd.params.indexWhere(_._1 == "guarded")
        i >= 0 && i < args.size && args(i) == Term.BoolLit(false)
      }

    /** The functions that `f` calls, but those of the calls that pass `false` as `guarded`. */
    def liveCalls(f: Function): Seq[String] = calls(f, live = true)

    def calls(f: Function, live: Boolean = false): Seq[String] = {
      def go(t: Term): Seq[String] = t match {
        case Term.Call(g, args) if live && guardOff(g, args) => args.flatMap(go)
        case Term.Call(g, args) => g +: args.flatMap(go)
        case Term.Ctor(_, args) => args.flatMap(go)
        case Term.Builtin(_, args) => args.flatMap(go)
        case Term.Let(bs, b) => bs.flatMap(b => go(b._2)) ++ go(b)
        case Term.LetBang(bs, b) => bs.flatMap(b => go(b._2)) ++ go(b)
        case Term.If(c, a, b) => go(c) ++ go(a) ++ go(b)
        case Term.Match(s, cs) => go(s) ++ cs.flatMap(c => go(c._2))
        case Term.Quant(_, _, b) => go(b)
        case _ => Seq()
      }
      (f.body match {
        case Body.Term(t) => go(t)
        case Body.Cases(_, cs) => cs.flatMap(c => go(c._2))
        case Body.Abstract => Seq()
      }).distinct
    }

    private def body(f: Function, d: Int): String = f.body match {
      case Body.Term(t) => s"${ind(d)}${term(t, d)}\n"
      case Body.Cases(x, cases) =>
        val cs = cases.map { case (p, b) => s"${ind(d)}| ${pattern(p)} =>\n${ind(d + 1)}${term(b, d + 1)}\n" }.mkString
        s"${ind(d)}match ${name(x)} with\n$cs"
      case Body.Abstract => throw SpecError(s"${f.name} is declared, not defined")
    }

    def function(f: Function): String = {
      val tps = (f.params.flatMap(p => params(p._2)) ++ params(f.result)).distinct
      val tpsS = tps.map(t => s" {$t : Type}").mkString
      val o = if (relative(f.name)) " (O : Oracle)" else ""
      val ps = f.params.map { case (x, t) => s" (${name(x)} : ${tpe(t)})" }.mkString
      s"def ${name(f.name)}$tpsS$o$ps : ${tpe(f.result)} :=\n" + body(f, 1) +
      measures.get(f.name).map(m => m.linesIterator.map(l => s"$l\n").mkString).getOrElse("")
    }

    private def oracleFunctions: Seq[Function] = spec.functions.filter(f => oracle(f.name))

    /** The functions that the oracle gives. */
    def oracleStructure: String = {
      val b = new StringBuilder
      b ++= "/-- The functions of the semantics that quantify over values and are defined in terms of\n"
      b ++= "themselves, through the evaluation of the functions that values hold. Such a definition is no\n"
      b ++= "recursion that Lean accepts, so the semantics is relative to an oracle that gives them, and\n"
      b ++= "`Oracle.Sound` states that the oracle gives them as the semantics defines them. -/\n"
      b ++= "structure Oracle : Type where\n"
      for (f <- oracleFunctions) {
        if ((f.params.flatMap(p => params(p._2)) ++ params(f.result)).nonEmpty)
          throw SpecError(s"${f.name} quantifies, is recursive, and has type parameters")
        b ++= s"  ${name(f.name)} : ${(f.params.map(p => tpe(p._2, atom = true)) :+ tpe(f.result, atom = true)).mkString(" → ")}\n"
      }
      b.result()
    }

    /** The equations of the functions that the oracle gives. */
    def oracleSound: String = {
      val b = new StringBuilder
      def field(f: Function): Unit = {
        val ps = f.params.map { case (x, t) => s" (${name(x)} : ${tpe(t)})" }.mkString
        val args = f.params.map(p => " " + name(p._1)).mkString
        val wf = if (questions(f.name)) s" W (Question.${name(f.name)}$args) →" else ""
        b ++= s"  ${name(f.name)} : ∀$ps,$wf O.${name(f.name)}$args = (\n${body(f, 2)}${ind(2)})\n"
      }
      b ++= "/-- The oracle gives each of its functions that isn't a question as the semantics defines it. -/\n"
      b ++= "structure Oracle.SoundRest (O : Oracle) : Prop where\n"
      oracleFunctions.filterNot(f => questions(f.name) || declared(f.name)).foreach(field)
      b ++= "\n/-- The oracle gives each of its functions as the semantics defines it, and answers each\n"
      b ++= "question of `W` as the semantics defines it. -/\n"
      b ++= "structure Oracle.SoundOn (O : Oracle) (W : Question → Prop) : Prop extends Oracle.SoundRest O where\n"
      questionFunctions.foreach(field)
      b ++= "\n/-- The oracle gives each of its functions as the semantics defines it, and answers each\n"
      b ++= "well-founded question as the semantics defines it. -/\n"
      b ++= "abbrev Oracle.Sound (O : Oracle) : Prop := O.SoundOn O.WF\n"
      b.result()
    }

    /** The oracle `O` with the answers `qa` to the questions. */
    def oracleWithAnswers: String = {
      val b = new StringBuilder
      b ++= "/-- The oracle `O` with the answers `qa` to the questions. -/\n"
      b ++= "def Oracle.withAnswers (O : Oracle) (qa : Question → Bool) : Oracle :=\n"
      b ++= "  { O with\n"
      b ++= questionFunctions.map { f =>
        val args = f.params.map(p => " " + name(p._1)).mkString
        s"    ${name(f.name)} := fun$args => qa (Question.${name(f.name)}$args)"
      }.mkString(",\n")
      b ++= " }\n"
      b.result()
    }

    /** The conditions on the oracle: the functions named `respects-...`, which hold of all their
      * arguments. */
    def conditions: Seq[Function] = spec.functions.filter(_.name.startsWith(LeanBackend.condition))

    def oracleRespects: String = {
      val b = new StringBuilder
      b ++= "/-- The oracle gives the same answers on equivalent values. -/\n"
      b ++= "structure Oracle.Respects (O : Oracle) : Prop where\n"
      for (f <- conditions) {
        if (!relative(f.name)) throw SpecError(s"${f.name} doesn't depend on the oracle")
        val ps = f.params.map { case (x, t) => s" (${name(x)} : ${tpe(t)})" }.mkString
        val args = f.params.map(p => " " + name(p._1)).mkString
        b ++= s"  ${name(f.name.stripPrefix(LeanBackend.condition))} : ∀$ps, ${name(f.name)} O$args = true\n"
      }
      b.result()
    }
  }

  /** The prefix of the names of the functions that are conditions on the oracle. */
  val condition = "respects-"

  /** The Lean source of `spec`, read from `source`, in `namespace`. `measures` maps the names of
    * functions to the `termination_by` and `decreasing_by` clauses that end their definitions. */
  def apply(spec: Spec, source: String, namespace: String,
      measures: Map[String, String] = Map(), assumed: Set[String] = Set(),
      questions: Set[String] = LeanBackend.questions): String = {
    val w = new Writer(spec, measures, assumed, questions)
    val b = new StringBuilder
    b ++= "/- Copyright 2009-2026 EPFL, Lausanne -/\nmodule\n\n@[expose] public section\n\n"
    b ++= s"-- Generated from $source by inox.semantics.Codegen. Do not edit: change $source\n"
    b ++= "-- and regenerate (see proofs/README.md).\n\n"
    b ++= "set_option autoImplicit false\n"
    b ++= "set_option linter.unusedVariables false\n\n"
    b ++= s"namespace $namespace\n\n"
    b ++= "/-- The names of variables, functions, constructors, sorts and fields. -/\n"
    b ++= "abbrev Id := String\n\n"

    val datatypes = spec.datatypes.filterNot(dt => isLeanList(dt) || isLeanOption(dt))
    val byName = datatypes.map(dt => dt.name -> dt).toMap
    for (group <- components[Datatype](datatypes,
        dt => dt.ctors.flatMap(_.fields.flatMap(f => named(f._2))).distinct.flatMap(byName.get))) {
      val recursive = group.size > 1
      if (recursive) b ++= "mutual\n"
      b ++= group.map(w.datatype).mkString("\n")
      if (recursive) b ++= "end\n"
      b ++= "\n"
    }

    if (measures.values.exists(_.contains("pair_decreasing"))) {
      b ++= "/-- Proves that a call of a function that matches types decreases its measure. -/\n"
      b ++= "macro \"pair_lt\" : tactic => `(tactic| first | omega | (simp; done) | (simp; omega))\n\n"
      b ++= "macro \"pair_decreasing\" : tactic => `(tactic| first\n"
      b ++= "  | (apply Prod.Lex.right; apply Prod.Lex.right; decide)\n"
      b ++= "  | (apply Prod.Lex.right; apply Prod.Lex.left; pair_lt)\n"
      b ++= "  | (apply Prod.Lex.left; pair_lt))\n\n"
    }
    b ++= "noncomputable section\n\n"
    b ++= "open Classical\n\n"
    if (w.questions.nonEmpty) b ++= w.questionType + "\n"
    if (w.oracle.nonEmpty) b ++= w.oracleStructure + "\n"
    val functions = spec.functions.filterNot(f => w.oracle(f.name))
    for (group <- components[Function](functions,
        f => w.calls(f).filterNot(w.oracle).flatMap(spec.functionsByName.get))) {
      val recursive = group.size > 1
      if (recursive) b ++= "mutual\n"
      b ++= group.map(w.function).mkString("\n")
      if (recursive) b ++= "end\n"
      b ++= "\n"
    }
    if (w.questions.nonEmpty) {
      val asking = spec.functions.filter(f => w.asking(f.name))
      for (group <- components[Function](asking, f => w.askingCalls(f).flatMap(spec.functionsByName.get))) {
        val recursive = group.size > 1
        if (recursive) b ++= "mutual\n"
        b ++= group.map(w.withFunction).mkString("\n")
        if (recursive) b ++= "end\n"
        b ++= "\n"
      }
      b ++= w.oracleDet + "\n"
      b ++= w.oracleWithAnswers + "\n"
    }
    if (w.oracle.nonEmpty) b ++= w.oracleSound + "\n"
    if (w.conditions.nonEmpty) b ++= w.oracleRespects + "\n"
    b ++= "end\n\n"
    b ++= s"end $namespace\n"
    b.result()
  }
}
