/* Copyright 2009-2026 EPFL, Lausanne */

package inox.collections

import java.util.concurrent.ConcurrentHashMap

/** A mutable hash map that several threads can update at once, and that can only be looked up,
  * not iterated over, as the order of its entries depends on the hash codes of its keys (see
  * [[OrderedSet]]): it is for the caches that are shared between threads, such as those of the
  * symbols or of the evaluators, which the verification conditions use in parallel.
  *
  * Its keys and values can't be null.
  */
opaque type ConcurrentLookupMap[K, V] = ConcurrentHashMap[K, V]

object ConcurrentLookupMap {
  def empty[K, V]: ConcurrentLookupMap[K, V] = new ConcurrentHashMap[K, V] // scalafix:ok NoHashCollections; lookups only

  extension [K, V](map: ConcurrentLookupMap[K, V]) {
    def get(key: K): Option[V] = Option(map.get(key))
    def apply(key: K): V = {
      val value = map.get(key)
      if (value == null) throw new NoSuchElementException(s"key not found: $key")
      value
    }
    def getOrElse[V1 >: V](key: K, default: => V1): V1 = {
      val value = map.get(key)
      if (value == null) default else value
    }
    infix def contains(key: K): Boolean = map.containsKey(key)

    def update(key: K, value: V): Unit = map.put(key, value)
    /** Adds the entry unless `key` has a value, which it then returns. */
    def putIfAbsent(key: K, value: V): Option[V] = Option(map.putIfAbsent(key, value))
    def remove(key: K): Option[V] = Option(map.remove(key))

    /** The value of `key`, computing it with `op` if it has none. Two threads can both compute the
      * value of a key, and the first one to add it wins. `op` can use the map, for other keys. */
    def getOrElseUpdate(key: K, op: => V): V = {
      val value = map.get(key)
      if (value != null) value
      else {
        val computed = op
        val previous = map.putIfAbsent(key, computed)
        if (previous == null) computed else previous
      }
    }

    /** The value of `key`, computing it with `op` if it has none, at most once for each key: the
      * threads that ask for the key meanwhile wait for it. `op` must not update the map. */
    def computeIfAbsent(key: K)(op: K => V): V = map.computeIfAbsent(key, k => op(k))

    def size: Int = map.size
    def isEmpty: Boolean = map.isEmpty
    def clear(): Unit = map.clear()

    /** Removes all the entries and calls `f` on their values, in no particular order, as to release
      * the resources that they hold. */
    def drain(f: V => Unit): Unit = {
      val it = map.keySet.iterator
      while (it.hasNext) {
        val value = map.remove(it.next())
        if (value != null) f(value)
      }
    }
  }
}
