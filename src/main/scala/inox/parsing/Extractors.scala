/* Copyright 2017 EPFL, Lausanne */

package inox
package parsing

import inox.collections.*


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

    def matching(index: Int, value: Any): Match = OrderedMap(index -> value)
    val empty: Match = OrderedMap()
    val success = Some(OrderedMap[Int, Any]())
    val fail = None
  }
}
