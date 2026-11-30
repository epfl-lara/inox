/* Copyright 2009-2018 EPFL, Lausanne */

package inox.utils

import scala.collection.immutable.VectorMap

class UniqueCounter[K] {

  private var globalId = -1
  private var nameIds = VectorMap[K, Int]().withDefaultValue(-1)

  def next(key: K): Int = synchronized {
    nameIds += key -> (1+nameIds(key))
    nameIds(key)
  }

  def nextGlobal = synchronized {
    globalId += 1
    globalId
  }

  /** Makes `nextGlobal` return values above `id` from now on. */
  def reserveGlobal(id: Int): Unit = synchronized {
    if (id > globalId) globalId = id
  }

  def current = nameIds
}
