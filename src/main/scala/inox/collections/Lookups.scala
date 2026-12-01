/* Copyright 2009-2026 EPFL, Lausanne */

package inox.collections

import scala.collection.immutable.{HashMap, HashSet}

/** A hash map that can only be looked up, not iterated over, as the order of its entries depends on
  * the hash codes of its keys (see [[OrderedSet]]): the maps that are only used for lookups can keep
  * the speed of hash maps without making a run depend on the global ids of identifiers. */
opaque type LookupMap[K, +V] = HashMap[K, V @scala.annotation.unchecked.uncheckedVariance]

object LookupMap {
  def empty[K, V]: LookupMap[K, V] = HashMap.empty // scalafix:ok NoHashCollections
  def apply[K, V](entries: (K, V)*): LookupMap[K, V] = from(entries)
  def from[K, V](entries: IterableOnce[(K, V)]): LookupMap[K, V] = HashMap.from(entries) // scalafix:ok NoHashCollections

  extension [K, V](map: LookupMap[K, V]) {
    def apply(key: K): V = map(key)
    def get(key: K): Option[V] = map.get(key)
    def getOrElse[V1 >: V](key: K, default: => V1): V1 = map.getOrElse(key, default)
    infix def contains(key: K): Boolean = map.contains(key)
    def updated[V1 >: V](key: K, value: V1): LookupMap[K, V1] = map.updated(key, value)
    def +[V1 >: V](entry: (K, V1)): LookupMap[K, V1] = map + entry
    def ++[V1 >: V](entries: IterableOnce[(K, V1)]): LookupMap[K, V1] = map ++ entries
    def removed(key: K): LookupMap[K, V] = map.removed(key)
    def size: Int = map.size
    def isEmpty: Boolean = map.isEmpty
  }
}

/** A hash set that can only be looked up, not iterated over (see [[LookupMap]]). */
opaque type LookupSet[A] = HashSet[A]

object LookupSet {
  def empty[A]: LookupSet[A] = HashSet.empty // scalafix:ok NoHashCollections
  def apply[A](elems: A*): LookupSet[A] = from(elems)
  def from[A](elems: IterableOnce[A]): LookupSet[A] = HashSet.from(elems) // scalafix:ok NoHashCollections

  extension [A](set: LookupSet[A]) {
    def apply(elem: A): Boolean = set.contains(elem)
    infix def contains(elem: A): Boolean = set.contains(elem)
    def +(elem: A): LookupSet[A] = set + elem
    def ++(elems: IterableOnce[A]): LookupSet[A] = set ++ elems
    def -(elem: A): LookupSet[A] = set - elem
    def size: Int = set.size
    def isEmpty: Boolean = set.isEmpty
  }
}
