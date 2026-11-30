/* Copyright 2009-2026 EPFL, Lausanne */

package inox.collections

import scala.collection.immutable.{AbstractMap, HashMap, StrictOptimizedMapOps}
import scala.collection.mutable.ReusableBuilder
import scala.collection.{MapFactory, MapFactoryDefaults}

/** An immutable map that iterates over its entries in the order in which their keys were first
  * added, and whose key set is an [[OrderedSet]].
  *
  * The key set of a [[scala.collection.immutable.VectorMap]] iterates in order, but builds hash sets
  * when it is transformed, as with `m.keySet ++ s` or `m.keys.map(f)` (see [[OrderedSet]] for why
  * hash sets are avoided), and a `VectorMap` looks up the value of each key when it iterates over
  * its entries or values. The key set of an `OrderedMap` is an `OrderedSet`, so that all its
  * transformations are ordered, and it iterates over its entries without looking them up.
  *
  * Maps of at most four entries are `Map1` to `Map4`, which keep insertion order. Larger maps keep
  * their entries in a vector, in order, with null for the removed ones, and the position of each key
  * in a hash map.
  */
final class OrderedMap[K, +V] private (
  // the maps of at most `SmallSize` entries
  private val small: Map[K, V],
  // the position of each key in `slots`, for the larger maps, when `small` is null
  private val index: HashMap[K, Int],
  // the entries of the larger maps, null for those that were removed
  private val slots: Vector[(K, V)],
  // the number of nulls in `slots`
  private val removedCount: Int
) extends AbstractMap[K, V]
     with StrictOptimizedMapOps[K, V, OrderedMap, OrderedMap[K, V]]
     with MapFactoryDefaults[K, V, OrderedMap, Iterable] {
  import OrderedMap._

  override def mapFactory: MapFactory[OrderedMap] = OrderedMap

  private def isSmall: Boolean = small ne null

  def get(key: K): Option[V] =
    if (isSmall) small.get(key)
    else {
      val i = index.getOrElse(key, -1)
      if (i < 0) None else Some(slots(i)._2)
    }

  override def getOrElse[V1 >: V](key: K, default: => V1): V1 =
    if (isSmall) small.getOrElse(key, default)
    else {
      val i = index.getOrElse(key, -1)
      if (i < 0) default else slots(i)._2
    }

  override def apply(key: K): V =
    if (isSmall) small(key)
    else {
      val i = index.getOrElse(key, -1)
      if (i < 0) default(key) else slots(i)._2
    }

  override def contains(key: K): Boolean = if (isSmall) small.contains(key) else index.contains(key)

  def iterator: Iterator[(K, V)] =
    if (isSmall) small.iterator
    else if (removedCount == 0) slots.iterator
    else slots.iterator.filter(_ != null)

  override def keysIterator: Iterator[K] = iterator.map(_._1)
  override def valuesIterator: Iterator[V] = iterator.map(_._2)

  override def foreach[U](f: ((K, V)) => U): Unit =
    if (isSmall) small.foreach(f)
    else slots.foreach(entry => if (entry != null) f(entry))

  override def foreachEntry[U](f: (K, V) => U): Unit =
    if (isSmall) small.foreachEntry(f)
    else slots.foreach(entry => if (entry != null) f(entry._1, entry._2))

  def updated[V1 >: V](key: K, value: V1): OrderedMap[K, V1] =
    if (isSmall) {
      if (small.size < SmallSize || small.contains(key)) new OrderedMap(small.updated(key, value), null, null, 0)
      else {
        // the entries of `small`, then the new one
        fromDistinct((small.iterator ++ Iterator.single(key -> value)).toVector)
      }
    } else {
      val i = index.getOrElse(key, -1)
      if (i >= 0) {
        val (k, v) = slots(i)
        if (v.asInstanceOf[AnyRef] eq value.asInstanceOf[AnyRef]) this
        else new OrderedMap(null, index, slots.updated(i, k -> value), removedCount)
      } else new OrderedMap(null, index.updated(key, slots.length), slots :+ (key -> value), removedCount)
    }

  def removed(key: K): OrderedMap[K, V] =
    if (isSmall) {
      if (small.contains(key)) new OrderedMap(small.removed(key), null, null, 0) else this
    } else {
      val i = index.getOrElse(key, -1)
      if (i < 0) this
      else if (index.size - 1 <= SmallSize || (removedCount + 1) * 2 > slots.length) {
        // rebuilds the map without the removed entries
        OrderedMap.from(iterator.filter(_._1 != key))
      } else new OrderedMap(null, index.removed(key), slots.updated(i, null), removedCount + 1)
    }

  // built once, when it is first needed
  @transient private lazy val orderedKeys: OrderedSet[K] = OrderedSet.from(keysIterator)

  /** The keys of the map, in its order, as an [[OrderedSet]]. */
  override def keySet: OrderedSet[K] = orderedKeys
  override def keys: OrderedSet[K] = orderedKeys

  override def size: Int = if (isSmall) small.size else index.size
  override def knownSize: Int = size
  override def isEmpty: Boolean = isSmall && small.isEmpty

  override protected def className: String = "OrderedMap"
}

object OrderedMap extends MapFactory[OrderedMap] {
  /** The sizes up to which an ordered map is one of `Map1` to `Map4`, whose updates keep the order. */
  private final val SmallSize = 4

  private val EmptyMap = new OrderedMap[Any, Nothing](Map.empty, null, null, 0) // scalafix:ok NoHashCollections; at most SmallSize entries

  def empty[K, V]: OrderedMap[K, V] = EmptyMap.asInstanceOf[OrderedMap[K, V]]

  def from[K, V](entries: IterableOnce[(K, V)]): OrderedMap[K, V] = entries match {
    case map: OrderedMap[K @unchecked, V @unchecked] => map
    case _ => (newBuilder[K, V] ++= entries).result()
  }

  /** The map of `entries`, whose keys are distinct and more than `SmallSize`. */
  private def fromDistinct[K, V](entries: Vector[(K, V)]): OrderedMap[K, V] = {
    val index = HashMap.newBuilder[K, Int] // scalafix:ok NoHashCollections; lookups only
    var i = 0
    val it = entries.iterator
    while (it.hasNext) { index.addOne(it.next()._1 -> i); i += 1 }
    new OrderedMap(null, index.result(), entries, 0)
  }

  /** Adds the entries to a small map until it has more than `SmallSize` of them, and then keeps the
    * entries in order, with the position of each key in a hash map, until the result is built. */
  def newBuilder[K, V]: ReusableBuilder[(K, V), OrderedMap[K, V]] = new ReusableBuilder[(K, V), OrderedMap[K, V]] {
    private var map: OrderedMap[K, V] = empty
    private var positions: java.util.HashMap[K, Integer] = null // scalafix:ok NoHashCollections; lookups only
    private var entries: scala.collection.mutable.ArrayBuffer[(K, V)] = null

    def clear(): Unit = { map = empty; positions = null; entries = null }

    def result(): OrderedMap[K, V] = {
      val result = if (positions eq null) map else fromDistinct(entries.toVector)
      clear()
      result
    }

    private def add(entry: (K, V)): Unit = {
      val i = positions.putIfAbsent(entry._1, entries.length)
      if (i eq null) entries.addOne(entry)
      else entries(i) = entries(i)._1 -> entry._2 // keeps the first key, as `updated`
    }

    def addOne(entry: (K, V)): this.type = {
      if (positions ne null) add(entry)
      else if (map.size < SmallSize || map.contains(entry._1)) map = map.updated(entry._1, entry._2)
      else {
        positions = new java.util.HashMap[K, Integer] // scalafix:ok NoHashCollections; lookups only
        entries = new scala.collection.mutable.ArrayBuffer[(K, V)]
        map.foreach(add)
        add(entry)
      }
      this
    }
  }
}
