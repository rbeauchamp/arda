module

public import Arda.CLI

public def main (args : List String) : IO UInt32 :=
  Arda.CLI.run args
