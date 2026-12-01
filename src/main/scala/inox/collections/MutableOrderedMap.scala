/* Copyright 2009-2026 EPFL, Lausanne */

package inox.collections

import scala.collection.generic.DefaultSerializable
import scala.collection.mutable.{AbstractMap, Builder, GrowableBuilder, LinkedHashMap, MapOps, SeqMap}
import scala.collection.{
  AbstractSet,
  IterableFactory,
  MapFactory,
  MapFactoryDefaults,
  StrictOptimizedIterableOps,
  StrictOptimizedMapOps,
  mutable
}

/** A mutable map that iterates over its entries in the order in which their keys were first added,
  * as a [[scala.collection.mutable.LinkedHashMap]], whose key set and transformations are ordered
  * collections.
  *
  * The key set of a `LinkedHashMap` iterates in order, but builds hash sets when it is transformed,
  * as with `m.keySet ++ s` or `m.keys.map(f)` (see [[OrderedSet]] for why hash sets are avoided). The
  * key set of a `MutableOrderedMap` is a view of its keys, as that of a `LinkedHashMap`, whose
  * transformations are `OrderedSet`s. The transformations of the map itself, such as `map` or `++`,
  * are `MutableOrderedMap`s. The entries are kept in a `LinkedHashMap`, which is not meant to be
  * extended (it is to become final).
  */
final class MutableOrderedMap[K, V] private (entries: LinkedHashMap[K, V])
  extends AbstractMap[K, V]
     with SeqMap[K, V]
     with MapOps[K, V, MutableOrderedMap, MutableOrderedMap[K, V]]
     with StrictOptimizedIterableOps[(K, V), mutable.Iterable, MutableOrderedMap[K, V]]
     with StrictOptimizedMapOps[K, V, MutableOrderedMap, MutableOrderedMap[K, V]]
     with MapFactoryDefaults[K, V, MutableOrderedMap, mutable.Iterable]
     with DefaultSerializable {

  def this() = this(new LinkedHashMap[K, V]) // scalafix:ok NoHashCollections; its key set is never exposed

  override def mapFactory: MapFactory[MutableOrderedMap] = MutableOrderedMap

  private final class Keys extends AbstractSet[K] {
    def contains(key: K): Boolean = entries.contains(key)
    def iterator: Iterator[K] = entries.keysIterator
    def diff(that: scala.collection.Set[K]): OrderedSet[K] = OrderedSet.from(iterator.filterNot(that))
    override def iterableFactory: IterableFactory[OrderedSet] = OrderedSet
    override def size: Int = entries.size
    override def knownSize: Int = entries.knownSize
    override protected def className: String = "MutableOrderedMap.Keys"
  }

  /** The keys of the map, in its order, as a view whose transformations are [[OrderedSet]]s. */
  override def keySet: scala.collection.Set[K] = new Keys

  def get(key: K): Option[V] = entries.get(key)
  override def apply(key: K): V = entries(key)
  override def getOrElse[V1 >: V](key: K, default: => V1): V1 = entries.getOrElse(key, default)
  override infix def contains(key: K): Boolean = entries.contains(key)

  def addOne(entry: (K, V)): this.type = { entries.addOne(entry); this }
  def subtractOne(key: K): this.type = { entries.subtractOne(key); this }
  override def update(key: K, value: V): Unit = entries.update(key, value)
  override def put(key: K, value: V): Option[V] = entries.put(key, value)
  override def remove(key: K): Option[V] = entries.remove(key)
  override def getOrElseUpdate(key: K, op: => V): V = entries.getOrElseUpdate(key, op)
  override def updateWith(key: K)(remappingFunction: Option[V] => Option[V]): Option[V] =
    entries.updateWith(key)(remappingFunction)
  override def clear(): Unit = entries.clear()

  def iterator: Iterator[(K, V)] = entries.iterator
  override def keysIterator: Iterator[K] = entries.keysIterator
  override def valuesIterator: Iterator[V] = entries.valuesIterator
  override def foreach[U](f: ((K, V)) => U): Unit = entries.foreach(f)
  override def foreachEntry[U](f: (K, V) => U): Unit = entries.foreachEntry(f)
  override def head: (K, V) = entries.head
  override def headOption: Option[(K, V)] = entries.headOption
  override def last: (K, V) = entries.last
  override def lastOption: Option[(K, V)] = entries.lastOption

  override def size: Int = entries.size
  override def knownSize: Int = entries.knownSize
  override def isEmpty: Boolean = entries.isEmpty

  override def clone(): MutableOrderedMap[K, V] = new MutableOrderedMap(entries.clone())

  override protected def className: String = "MutableOrderedMap"
}

object MutableOrderedMap extends MapFactory[MutableOrderedMap] {
  def empty[K, V]: MutableOrderedMap[K, V] = new MutableOrderedMap[K, V]
  def from[K, V](entries: IterableOnce[(K, V)]): MutableOrderedMap[K, V] = empty[K, V] ++= entries
  def newBuilder[K, V]: Builder[(K, V), MutableOrderedMap[K, V]] = new GrowableBuilder(empty[K, V])
}
