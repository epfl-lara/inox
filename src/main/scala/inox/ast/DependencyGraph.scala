/* Copyright 2009-2018 EPFL, Lausanne */

package inox
package ast

import inox.collections.*

import utils.Lazy
import utils.Graphs._

trait DependencyGraph extends CallGraph { self =>
  import trees._

  protected trait SortCollector extends Collector {
    override def traverse(tpe: Type): Unit = tpe match {
      case ADTType(id, _) =>
        register(id)
        super.traverse(tpe)
      case _ =>
        super.traverse(tpe)
    }

    override def traverse(expr: Expr): Unit = expr match {
      case ADT(id, _, _) =>
        register(symbols.getConstructor(id).sort)
        super.traverse(expr)
      case _ =>
        super.traverse(expr)
    }
  }
  // Used as a default implementation for the trait SortCollector
  protected class ConcreteSortCollector(override val trees: self.trees.type) extends SortCollector {
    def this() = this(self.trees)
  }

  protected def getSortCollector: Collector = new ConcreteSortCollector

  private def collectSorts(fd: FunDef): Set[Identifier] = {
    val collector = getSortCollector
    collector.traverse(fd)
    collector.result
  }

  private def collectSorts(sort: ADTSort): Set[Identifier] = {
    val collector = getSortCollector
    collector.traverse(sort)
    collector.result
  }

  private def collectCalls(sort: ADTSort): Set[Identifier] = {
    val collector = getFunctionCollector
    collector.traverse(sort)
    collector.result
  }

  protected def computeDependencyGraph: DiGraph[Identifier, SimpleEdge[Identifier]] = {
    var g = callGraph
    for ((_, fd) <- symbols.functions; id <- collectSorts(fd)) {
      g += SimpleEdge(fd.id, id)
    }
    for ((_, sort) <- symbols.sorts) {
      for (id <- collectSorts(sort)) g += SimpleEdge(sort.id, id)
      for (id <- collectCalls(sort)) g += SimpleEdge(sort.id, id)
    }
    g
  }

  @inline def dependencyGraph: DiGraph[Identifier, SimpleEdge[Identifier]] = _dependencyGraph.get
  private val _dependencyGraph: Lazy[DiGraph[Identifier, SimpleEdge[Identifier]]] = Lazy(computeDependencyGraph)

  def dependsOn(from: Identifier, to: Identifier): Boolean = {
    dependencies(from) contains to
  }

  def dependencies(from: Identifier): Set[Identifier] = {
    val transitive = transitiveDependencies
    transitive.index.get(from).fold(OrderedSet.empty[Identifier])(i => transitive.dependencies(transitive.componentOf(i)))
  }

  /** The transitive dependencies of every node of the dependency graph, computed once.
    *
    * The nodes are numbered, and the strongly connected components found with Tarjan's algorithm, which completes
    * a component only after all the components it reaches. The dependencies of a component are then built from
    * those of the components it depends on, which every member shares.
    */
  private final class TransitiveDependencies(graph: DiGraph[Identifier, SimpleEdge[Identifier]]) {
    private val nodes: Array[Identifier] = graph.N.toArray
    val index: LookupMap[Identifier, Int] = LookupMap.from(nodes.iterator.zipWithIndex)
    private val successors: Array[Array[Int]] = nodes.map(node => graph.succ(node).iterator.map(index(_)).toArray)

    val componentOf: Array[Int] = Array.fill(nodes.length)(-1)
    private var components = List.empty[List[Int]]
    private var componentCount = 0

    locally {
      // Iterative Tarjan, so that long dependency chains don't overflow the stack.
      val order = Array.fill(nodes.length)(-1)
      val lowlink = new Array[Int](nodes.length)
      val onStack = new Array[Boolean](nodes.length)
      var stack = List.empty[Int]
      var counter = 0

      for (root <- nodes.indices if order(root) < 0) {
        // Each frame is a node and the position of the next successor to visit.
        var frames = List((root, 0))
        order(root) = counter; lowlink(root) = counter; counter += 1
        stack = root :: stack; onStack(root) = true

        while (frames.nonEmpty) {
          val (node, next) = frames.head
          if (next < successors(node).length) {
            frames = (node, next + 1) :: frames.tail
            val succ = successors(node)(next)
            if (order(succ) < 0) {
              order(succ) = counter; lowlink(succ) = counter; counter += 1
              stack = succ :: stack; onStack(succ) = true
              frames = (succ, 0) :: frames
            } else if (onStack(succ)) {
              lowlink(node) = lowlink(node) min order(succ)
            }
          } else {
            frames = frames.tail
            if (frames.nonEmpty) {
              val parent = frames.head._1
              lowlink(parent) = lowlink(parent) min lowlink(node)
            }
            if (lowlink(node) == order(node)) {
              var members = List.empty[Int]
              var member = -1
              while (member != node) {
                member = stack.head
                stack = stack.tail
                onStack(member) = false
                componentOf(member) = componentCount
                members = member :: members
              }
              components = members :: components
              componentCount += 1
            }
          }
        }
      }
    }

    /** The dependencies of each component. A component only depends on components completed before it. */
    val dependencies: Array[Set[Identifier]] = {
      val result = new Array[Set[Identifier]](componentCount)
      for ((members, component) <- components.reverseIterator.zipWithIndex) {
        // A component reaches its own members only through a cycle.
        val cyclic = members.tail.nonEmpty || successors(members.head).contains(members.head)
        var deps: Set[Identifier] = if (cyclic) OrderedSet.from(members.map(nodes(_))) else OrderedSet.empty
        for (member <- members; succ <- successors(member)) {
          val next = componentOf(succ)
          // The dependencies of a component already reached are already included.
          if (next != component && !deps.contains(nodes(succ))) {
            deps = deps + nodes(succ) ++ result(next)
          }
        }
        result(component) = deps
      }
      result
    }
  }

  private lazy val transitiveDependencies: TransitiveDependencies = new TransitiveDependencies(dependencyGraph)
}
