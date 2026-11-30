/* Copyright 2017 EPFL, Lausanne */

package inox
package parsing

import scala.collection.immutable.VectorMap

trait Extractors
  extends IRs
     with ExpressionDeconstructors
     with TypeDeconstructors
     with ExpressionExtractors
     with DefinitionExtractors
     with TypeExtractors {

  trait Extractor
    extends ExpressionDeconstructor
       with TypeDeconstructor
       with ExpressionExtractor
       with DefinitionExtractor
       with TypeExtractor {

    type Match = Map[Int, Any]

    def matching(index: Int, value: Any): Match = VectorMap(index -> value)
    val empty: Match = VectorMap()
    val success = Some(VectorMap[Int, Any]())
    val fail = None
  }
}
