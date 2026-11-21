scalaVersion := "3.10.0"

Compile / unmanagedSourceDirectories += baseDirectory.value / "Tests"

updateClassifiers / transitiveClassifiers := Seq(Artifact.SourceClassifier)

Compile / compile := Def.uncached((Compile / compile).dependsOn(updateClassifiers).value)
