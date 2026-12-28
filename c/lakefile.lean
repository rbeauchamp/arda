import Lake
open Lake DSL

package arda_ffi where

target arda_ffi_o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "arda_ffi.o"
  let srcJob ← inputTextFile <| pkg.dir / "arda_ffi.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let traceArgs := #["-std=c11", "-O2", "-fPIC", "-U_FORTIFY_SOURCE", "-Wall", "-Wextra", "-Werror"]
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

target sqlite3_lib _pkg : Dynlib :=
  Job.async do
    if System.Platform.isOSX then
      let out ← IO.Process.output { cmd := "xcrun", args := #["--show-sdk-path"] }
      if out.exitCode != 0 then
        error s!"xcrun --show-sdk-path failed: {out.stderr}"
      let sdk := out.stdout.trimAscii.copy
      return { path := System.FilePath.mk sdk / "usr" / "lib" / "libsqlite3.tbd", name := "sqlite3" }
    else
      let pkgOut? ←
        try
          let out ← IO.Process.output { cmd := "pkg-config", args := #["--variable=libdir", "sqlite3"] }
          if out.exitCode == 0 && !out.stdout.trimAscii.isEmpty then
            pure (some (System.FilePath.mk out.stdout.trimAscii.copy))
          else
            pure none
        catch _ =>
          pure none
      let libDir : System.FilePath ←
        match pkgOut? with
        | some d => pure d
        | none =>
          if ← (System.FilePath.mk "/usr/lib/x86_64-linux-gnu/libsqlite3.so").pathExists then
            pure (System.FilePath.mk "/usr/lib/x86_64-linux-gnu")
          else if ← (System.FilePath.mk "/usr/lib/aarch64-linux-gnu/libsqlite3.so").pathExists then
            pure (System.FilePath.mk "/usr/lib/aarch64-linux-gnu")
          else
            pure (System.FilePath.mk "/usr/lib")
      return { path := libDir / "libsqlite3.so", name := "sqlite3" }
