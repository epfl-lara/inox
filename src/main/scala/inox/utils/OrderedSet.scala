/* Copyright 2009-2026 EPFL, Lausanne */

package inox.utils

import inox.orderedKeySet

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
final class OrderedSet[A] private (private val elems: VectorMap[A, Unit])
  extends AbstractSet[A]
     with StrictOptimizedSetOps[A, OrderedSet, OrderedSet[A]]
     with IterableFactoryDefaults[A, OrderedSet] {

  override def iterableFactory: IterableFactory[OrderedSet] = OrderedSet

  def contains(elem: A): Boolean = elems.contains(elem)

  def incl(elem: A): OrderedSet[A] =
    if (elems.contains(elem)) this else new OrderedSet(elems.updated(elem, ()))

  def excl(elem: A): OrderedSet[A] =
    if (elems.contains(elem)) new OrderedSet(elems.removed(elem)) else this

  def iterator: Iterator[A] = elems.keysIterator

  override def size: Int = elems.size
  override def knownSize: Int = elems.size
  override def isEmpty: Boolean = elems.isEmpty

  override protected def className: String = "OrderedSet"
}

object OrderedSet extends IterableFactory[OrderedSet] {
  private val EmptySet = new OrderedSet[Any](VectorMap.empty)

  def empty[A]: OrderedSet[A] = EmptySet.asInstanceOf[OrderedSet[A]]

  def from[A](source: IterableOnce[A]): OrderedSet[A] = source match {
    case set: OrderedSet[A @unchecked] => set
    case _ => (newBuilder[A] ++= source).result()
  }

  def newBuilder[A]: ReusableBuilder[A, OrderedSet[A]] = new ReusableBuilder[A, OrderedSet[A]] {
    private var elems = VectorMap.newBuilder[A, Unit]
    private val seen = new java.util.HashSet[A] // scalafix:ok NoHashCollections; lookups only
    def clear(): Unit = { elems = VectorMap.newBuilder[A, Unit]; seen.clear() }
    def result(): OrderedSet[A] = { val set = new OrderedSet(elems.result()); clear(); set }
    def addOne(elem: A): this.type = { if (seen.add(elem)) elems.addOne(elem -> ()); this }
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
    def toVectorMap[K1 >: K, V1 >: V]: VectorMap[K1, V1] = VectorMap.from(pairs)
  }

  extension [K, V](map: scala.collection.Map[K, V]) {
    /** The keys of `map`, in its order, as a set whose transformations are ordered too, unlike those
      * of `keySet` and `keys`, which build hash sets. */
    def orderedKeySet: OrderedSet[K] = OrderedSet.from(map.keysIterator)
  }

  extension [A, C <: Iterable[A]](elems: scala.collection.IterableOps[A, ?, C]) {
    /** As `groupBy`, with the groups in the order of their first elements. */
    def orderedGroupBy[K](key: A => K): VectorMap[K, C] = {
      // `key` is called once for each element, as it may build fresh trees
      val groups = elems.groupBy(key) // scalafix:ok NoHashCollections; reordered below
      val position = scala.collection.mutable.HashMap.empty[A, Int] // scalafix:ok NoHashCollections; lookups only
      for ((elem, i) <- elems.iterator.zipWithIndex) position.getOrElseUpdate(elem, i)
      // the elements of each group come in the order of `elems`, and its first one tells where it goes
      VectorMap.from(groups.toSeq.sortBy { case (_, group) => position(group.iterator.next()) })
    }

    /** As `groupMapReduce`, with the keys in the order of their first elements. */
    def orderedGroupMapReduce[K, B](key: A => K)(f: A => B)(reduce: (B, B) => B): VectorMap[K, B] = {
      val groups = scala.collection.mutable.LinkedHashMap.empty[K, B]
      for (elem <- elems.iterator) {
        val k = key(elem)
        val b = f(elem)
        groups.updateWith(k)(prev => Some(prev.fold(b)(reduce(_, b))))
      }
      VectorMap.from(groups)
    }

    /** As `groupMap`, with the groups in the order of their first elements. */
    def orderedGroupMap[K, B](key: A => K)(f: A => B): VectorMap[K, Seq[B]] = {
      val groups = scala.collection.mutable.LinkedHashMap.empty[K, scala.collection.immutable.VectorBuilder[B]]
      for (elem <- elems.iterator) groups.getOrElseUpdate(key(elem), new scala.collection.immutable.VectorBuilder[B]) += f(elem)
      VectorMap.from(groups.iterator.map { case (k, b) => k -> b.result() })
    }
  }
}
