
addSbtPlugin("org.scalameta" % "sbt-mdoc" % "2.10.0")

addSbtPlugin("com.github.sbt" % "sbt-git" % "3.0.0")

// sbt-git 3.0.0 still bundles JGit 5.13, which cannot resolve linked-worktree
// commondir metadata. JGit 7.8.1 supports that layout and requires Java 17+.
dependencyOverrides += "org.eclipse.jgit" % "org.eclipse.jgit" % "7.8.1.202611041320-r"


addSbtPlugin("com.eed3si9n" % "sbt-assembly" % "2.5.0")

// Test coverage: `sbt coverage test IntegrationTest/test coverageAggregate`
addSbtPlugin("org.scoverage" % "sbt-scoverage" % "2.4.4")

// The rules of `sbt "scalafix --check"` (see .scalafix.conf)
addSbtPlugin("ch.epfl.scala" % "sbt-scalafix" % "0.14.10")
