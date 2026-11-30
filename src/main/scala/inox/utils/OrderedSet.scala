/* Copyright 2009-2026 EPFL, Lausanne */

package inox.utils

import inox.MutableOrderedMap


import scala.collection.immutable.{AbstractSet, StrictOptimizedSetOps, VectorMap}
import scala.collection.mutable.ReusableBuilder
import scala.collection.{IterableFactory, IterableFactoryDefaults, IterableOnce}

/** An immutable set that iterates over its elements in the order in which they were first added.
  *
  * The hash sets iterate in the order of the hash codes of their elements, and those of identifiers
  * are their global ids, which depend on all the identifiers that the process built before: a
  * computation that iterates over a hash set of trees can then do things in a different order in
  * each run, such as sending the clauses of a formula to a solver. The sets that Inox builds are
  * ordered, so that the same inputs give the same outputs in each run (`scalafix --check` rejects
  * the code that builds hash sets and maps).
  *
  * The operations of [[scala.collection.immutable.SetOps]], such as `map`, `filter` or `++`, return
  * ordered sets, whose elements come in the order of the receiver and then of the argument.
  */
final class OrderedSet[A] private (
  // the sets of at most `SmallSize` elements, which `Set1` to `Set4` keep in insertion order
  private val small: Set[A],
  // the larger sets, when `small` is null
  private val large: VectorMap[A, Unit]
) extends AbstractSet[A]
     with StrictOptimizedSetOps[A, OrderedSet, OrderedSet[A]]
     with IterableFactoryDefaults[A, OrderedSet] {

  override def iterableFactory: IterableFactory[OrderedSet] = OrderedSet

  def contains(elem: A): Boolean = if (large eq null) small.contains(elem) else large.contains(elem)

  def incl(elem: A): OrderedSet[A] =
    if (large eq null) {
      if (small.contains(elem)) this
      else if (small.size < OrderedSet.SmallSize) new OrderedSet(small.incl(elem), null)
      else {
        val builder = VectorMap.newBuilder[A, Unit] // scalafix:ok NoHashCollections; the elements of OrderedSets
        small.foreach(e => builder.addOne(e -> ()))
        new OrderedSet(null, builder.addOne(elem -> ()).result())
      }
    } else if (large.contains(elem)) this
    else new OrderedSet(null, large.updated(elem, ()))

  def excl(elem: A): OrderedSet[A] =
    if (!contains(elem)) this
    else if (large eq null) new OrderedSet(small.excl(elem), null)
    else if (large.size > OrderedSet.SmallSize + 1) new OrderedSet(null, large.removed(elem))
    else OrderedSet.from(large.keysIterator.filter(_ != elem))

  def iterator: Iterator[A] = if (large eq null) small.iterator else large.keysIterator

  override def foreach[U](f: A => U): Unit = if (large eq null) small.foreach(f) else large.keysIterator.foreach(f)

  override def concat(that: IterableOnce[A]): OrderedSet[A] = that match {
    case _ if isEmpty => OrderedSet.from(that)
    case set: OrderedSet[A @unchecked] if set.isEmpty => this
    case _ =>
      // adds the new elements to this set, instead of building the whole set again
      var result = this
      val it = that.iterator
      while (it.hasNext) result = result.incl(it.next())
      result
  }

  override def size: Int = if (large eq null) small.size else large.size
  override def knownSize: Int = size
  override def isEmpty: Boolean = if (large eq null) small.isEmpty else large.isEmpty

  override protected def className: String = "OrderedSet"
}

object OrderedSet extends IterableFactory[OrderedSet] {
  /** The sizes up to which an ordered set is one of `Set1` to `Set4`, whose `incl` keeps the order. */
  private final val SmallSize = 4

  private val EmptySet = new OrderedSet[Any](Set.empty, null) // scalafix:ok NoHashCollections; at most SmallSize elements

  def empty[A]: OrderedSet[A] = EmptySet.asInstanceOf[OrderedSet[A]]

  def from[A](source: IterableOnce[A]): OrderedSet[A] = source match {
    case set: OrderedSet[A @unchecked] => set
    case _ => (newBuilder[A] ++= source).result()
  }

  def newBuilder[A]: ReusableBuilder[A, OrderedSet[A]] = new ReusableBuilder[A, OrderedSet[A]] {
    private var set: OrderedSet[A] = empty
    def clear(): Unit = set = empty
    def result(): OrderedSet[A] = set
    def addOne(elem: A): this.type = { set = set.incl(elem); this }
  }
}

/** The operations that build ordered collections, instead of the hash sets and maps that `toSet`,
  * `toMap` or `groupBy` build (see [[OrderedSet]]). */
object OrderedCollections {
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
}
