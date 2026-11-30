/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package certificates

import Checker.{SExpr, SList, Atom, fail}

/** The tags of the clauses of templates (see `ClauseTag` in Inox): a
  * template's line ends with `(tags <tag> ...)`, a tag per clause in the order of its asserts,
  * `(<case> <role>)` or `_` for a clause that the generator didn't tag. */
object Tags {
  /** A tag: the case of the template generator that made a clause and its role in that case. */
  final case class Tag(kase: String, role: String)

  /** The indices of a template's line and its tags, a tag per index when it has them. */
  def split(rest: List[SExpr], n: Int): (List[SExpr], Option[Vector[Option[Tag]]]) = rest.lastOption match {
    case Some(SList(Atom("tags") :: tags)) =>
      val indices = rest.init
      if (tags.size != indices.size) fail(s"template $n has ${tags.size} tags for ${indices.size} clauses")
      (indices, Some(tags.map {
        case Atom("_") => None
        case SList(List(Atom(k), Atom(r))) => Some(Tag(k, r))
        case other => fail(s"$other is not a tag of a clause of template $n")
      }.toVector))
    case _ => (rest, None)
  }
}
