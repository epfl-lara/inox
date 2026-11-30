/* Copyright 2009-2026 EPFL, Lausanne */

package inox
package utils

import org.scalatest.funsuite.AnyFunSuite

class Sha256Suite extends AnyFunSuite {

  private def hex(bytes: Array[Byte]): String = bytes.map(b => f"${b & 0xff}%02x").mkString

  private def sha(s: String): String = {
    val h = new Sha256
    h.update(s.getBytes("UTF-8"))
    hex(h.digest())
  }

  test("The digests of the FIPS 180-4 examples, and across block boundaries") {
    assert(sha("") == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    assert(sha("abc") == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
    assert(sha("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") ==
      "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")
    assert(sha("a" * 1000) == "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3")
  }

  test("Taking a digest leaves the hash as it was") {
    val h = new Sha256
    h.update("abc".getBytes("UTF-8"))
    assert(hex(h.digest()) == sha("abc"))
    h.update("def".getBytes("UTF-8"))
    assert(hex(h.digest()) == "bef57ec7f53a6d40beb640a780a639c83bc29ac8a9816f1fc6c5c6dcd93c4721")
  }

  test("The same digests as java.security") {
    val md = java.security.MessageDigest.getInstance("SHA-256")
    val bytes = Array.tabulate[Byte](10000)(i => (i * 31 + 7).toByte)
    for (n <- Seq(0, 1, 55, 56, 63, 64, 65, 119, 120, 128, 10000)) {
      md.reset()
      md.update(bytes, 0, n)
      val ours = new Sha256
      ours.update(bytes.take(n))
      assert(hex(ours.digest()) == hex(md.digest()), s"for $n bytes")
    }
  }
}
