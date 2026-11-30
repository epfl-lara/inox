/* Copyright 2009-2018 EPFL, Lausanne */

package inox.utils

import inox.{OrderedSet, toOrderedSet, toOrderedMap, orderedGroupBy, orderedGroupMap}

object SearchSpace {

  def reachable[A](sources: Set[A], generateNeighbors: A => Set[A], limit: Option[Int] = None): (Set[A], Boolean) = {
    require(limit forall(_ >= 0))
    def rec(seen: Set[A], toSee: Set[A], limit: Option[Int]): (Set[A], Boolean) = {
      (toSee.headOption, limit) match {
        case (None, _) =>
          (seen, true)
        case (_, Some(0)) =>
          (seen, false)
        case (Some(hd), _) =>
          val neighbors = generateNeighbors(hd)
          rec(seen + hd, toSee ++ neighbors -- (seen + hd), limit map {_ - 1})
      }
    }

    rec(OrderedSet(), sources, limit)
  }

}
