/* Copyright 2009-2026 EPFL, Lausanne */

package inox.utils

import scala.collection.immutable.{AbstractMap, StrictOptimizedMapOps, VectorMap}
import scala.collection.mutable.ReusableBuilder
import scala.collection.{MapFactory, MapFactoryDefaults}

/** An immutable map that iterates over its entries in the order in which their keys were first
  * added, as a [[scala.collection.immutable.VectorMap]], whose key set is an [[OrderedSet]].
  *
  * The key set of a `VectorMap` iterates in order, but builds hash sets when it is transformed, as
  * with `m.keySet ++ s` or `m.keys.map(f)` (see [[OrderedSet]] for why hash sets are avoided). The
  * key set of an `OrderedMap` is an `OrderedSet`, so that all its transformations are ordered.
  */
final class OrderedMap[K, +V] private (private val entries: VectorMap[K, V])
  extends AbstractMap[K, V]
     with StrictOptimizedMapOps[K, V, OrderedMap, OrderedMap[K, V]]
     with MapFactoryDefaults[K, V, OrderedMap, Iterable] {

  override def mapFactory: MapFactory[OrderedMap] = OrderedMap

  def get(key: K): Option[V] = entries.get(key)
  override def contains(key: K): Boolean = entries.contains(key)
  def iterator: Iterator[(K, V)] = entries.iterator
  override def keysIterator: Iterator[K] = entries.keysIterator
  override def valuesIterator: Iterator[V] = entries.valuesIterator

  def updated[V1 >: V](key: K, value: V1): OrderedMap[K, V1] = new OrderedMap(entries.updated(key, value))

  def removed(key: K): OrderedMap[K, V] =
    if (entries.contains(key)) new OrderedMap(entries.removed(key)) else this

  // built once, when it is first needed
  @transient private lazy val orderedKeys: OrderedSet[K] = OrderedSet.from(entries.keysIterator)

  /** The keys of the map, in its order, as an [[OrderedSet]]. */
  override def keySet: OrderedSet[K] = orderedKeys
  override def keys: OrderedSet[K] = orderedKeys

  override def size: Int = entries.size
  override def knownSize: Int = entries.size
  override def isEmpty: Boolean = entries.isEmpty

  override protected def className: String = "OrderedMap"
}

object OrderedMap extends MapFactory[OrderedMap] {
  private val EmptyMap = new OrderedMap[Any, Nothing](VectorMap.empty) // scalafix:ok NoHashCollections; the entries of OrderedMaps

  def empty[K, V]: OrderedMap[K, V] = EmptyMap.asInstanceOf[OrderedMap[K, V]]

  def from[K, V](entries: IterableOnce[(K, V)]): OrderedMap[K, V] = entries match {
    case map: OrderedMap[K @unchecked, V @unchecked] => map
    case _ => (newBuilder[K, V] ++= entries).result()
  }

  def newBuilder[K, V]: ReusableBuilder[(K, V), OrderedMap[K, V]] = new ReusableBuilder[(K, V), OrderedMap[K, V]] {
    private val entries = VectorMap.newBuilder[K, V] // scalafix:ok NoHashCollections; the entries of OrderedMaps
    def clear(): Unit = entries.clear()
    def result(): OrderedMap[K, V] = { val map = new OrderedMap(entries.result()); entries.clear(); map }
    def addOne(entry: (K, V)): this.type = { entries.addOne(entry); this }
  }
}
