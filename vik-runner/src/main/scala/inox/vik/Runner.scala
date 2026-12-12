/* Copyright 2009-2026 EPFL, Lausanne */

package inox.vik

import ch.epfl.lara.vik.Session
import java.io.{BufferedReader, InputStreamReader, PrintWriter}
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}
import scala.util.control.NonFatal

/** Each request executes the next SMT-LIB file in the same Vik session. */
object Runner {
  def main(args: Array[String]): Unit = {
    val script = Path.of(args(0))
    val in = new BufferedReader(new InputStreamReader(System.in, UTF_8))
    val out = new PrintWriter(System.out, true, UTF_8)
    var session = new Session()
    Iterator.continually(in.readLine()).takeWhile(line => line != null && line != "(exit)").foreach { _ =>
      val response = try {
        val text = Files.readString(script)
        if (text.trim == "(reset)") {
          session = new Session()
          "success"
        } else session.run(text).headOption.getOrElse("success")
      } catch {
        case NonFatal(e) =>
          val message = Option(e.getMessage).getOrElse(e.getClass.getSimpleName).replace("\"", "\"\"")
          s"""(error "$message")"""
      }
      out.println(response)
    }
  }
}
