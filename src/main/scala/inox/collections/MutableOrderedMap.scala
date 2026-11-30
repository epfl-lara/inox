/* Copyright 2009-2026 EPFL, Lausanne */

package inox.collections

import scala.collection.mutable.LinkedHashMap
import scala.collection.{AbstractSet, IterableFactory}

/** A mutable map that iterates over its entries in the order in which their keys were first added,
  * as a [[scala.collection.mutable.LinkedHashMap]], whose key set builds [[OrderedSet]]s when it is
  * transformed.
  *
  * The key set of a `LinkedHashMap` iterates in order, but builds hash sets when it is transformed,
  * as with `m.keySet ++ s` or `m.keys.map(f)` (see [[OrderedSet]] for why hash sets are avoided). The
  * key set of a `MutableOrderedMap` is a view of its keys, as that of a `LinkedHashMap`, whose
  * transformations are `OrderedSet`s. The transformations of the map itself, such as `map` or `++`,
  * are `LinkedHashMap`s, whose key sets are those of `LinkedHashMap`s.
  */
final class MutableOrderedMap[K, V] extends LinkedHashMap[K, V] {
  private final class Keys extends AbstractSet[K] {
    def contains(key: K): Boolean = MutableOrderedMap.this.contains(key)
    def iterator: Iterator[K] = keysIterator
    def diff(that: scala.collection.Set[K]): OrderedSet[K] = OrderedSet.from(iterator.filterNot(that))
    override def iterableFactory: IterableFactory[OrderedSet] = OrderedSet
    override def size: Int = MutableOrderedMap.this.size
    override def knownSize: Int = MutableOrderedMap.this.knownSize
    override protected def className: String = "MutableOrderedMap.Keys"
  }

  /** The keys of the map, in its order, as a view whose transformations are [[OrderedSet]]s. */
  override def keySet: scala.collection.Set[K] = new Keys
  override def keys: scala.collection.Set[K] = new Keys

  override def clone(): MutableOrderedMap[K, V] = MutableOrderedMap.from(this)
}

object MutableOrderedMap {
  def empty[K, V]: MutableOrderedMap[K, V] = new MutableOrderedMap[K, V]
  def apply[K, V](entries: (K, V)*): MutableOrderedMap[K, V] = from(entries)
  def from[K, V](entries: IterableOnce[(K, V)]): MutableOrderedMap[K, V] = {
    val map = new MutableOrderedMap[K, V]
    map ++= entries
    map
  }
}
