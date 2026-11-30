/* Copyright 2009-2026 EPFL, Lausanne */

package inox.collections

// The operations that build ordered collections, instead of the hash sets and maps that `toSet`,
// `toMap` or `groupBy` build (see [[OrderedSet]]).

extension [A](elems: IterableOnce[A]) {
  /** The set of `elems`, in their order. */
  def toOrderedSet[B >: A]: OrderedSet[B] = OrderedSet.from(elems)
}

extension [K, V](pairs: IterableOnce[(K, V)]) {
  /** The map of `pairs`, whose keys come in the order in which they first appear in `pairs`, and
    * whose values are the last ones that `pairs` gives them, as `toMap`. */
  def toOrderedMap[K1 >: K, V1 >: V]: OrderedMap[K1, V1] = OrderedMap.from(pairs)
}

extension [A, C <: Iterable[A]](elems: scala.collection.IterableOps[A, ?, C]) {
  /** As `groupBy`, with the groups in the order of their first elements. */
  def orderedGroupBy[K](key: A => K): OrderedMap[K, C] = {
    // `key` is called once for each element, as it may build fresh trees
    val groups = elems.groupBy(key) // scalafix:ok NoHashCollections; reordered below
    val position = scala.collection.mutable.HashMap.empty[A, Int] // scalafix:ok NoHashCollections; lookups only
    for ((elem, i) <- elems.iterator.zipWithIndex) position.getOrElseUpdate(elem, i)
    // the elements of each group come in the order of `elems`, and its first one tells where it goes
    OrderedMap.from(groups.toSeq.sortBy { case (_, group) => position(group.iterator.next()) })
  }

  /** As `groupMapReduce`, with the keys in the order of their first elements. */
  def orderedGroupMapReduce[K, B](key: A => K)(f: A => B)(reduce: (B, B) => B): OrderedMap[K, B] = {
    val groups = MutableOrderedMap.empty[K, B]
    for (elem <- elems.iterator) {
      val k = key(elem)
      val b = f(elem)
      groups.updateWith(k)(prev => Some(prev.fold(b)(reduce(_, b))))
    }
    OrderedMap.from(groups)
  }

  /** As `groupMap`, with the groups in the order of their first elements. */
  def orderedGroupMap[K, B](key: A => K)(f: A => B): OrderedMap[K, Seq[B]] = {
    val groups = MutableOrderedMap.empty[K, scala.collection.immutable.VectorBuilder[B]]
    for (elem <- elems.iterator) groups.getOrElseUpdate(key(elem), new scala.collection.immutable.VectorBuilder[B]) += f(elem)
    OrderedMap.from(groups.iterator.map { case (k, b) => k -> b.result() })
  }
}
