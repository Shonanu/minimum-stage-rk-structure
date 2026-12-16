import RK79.Catalogue

-- Review aid only. No theorem imports this file.
open RK79

def childText : RK79.Tree → String
| .leaf => ""
| .up t => "[" ++ childText t ++ "]"
| .join t u => childText t ++ childText u

def main : IO Unit := do
  IO.println "lean_index,order,gamma,brackets"
  for (t, i) in (RK79.Tree.catalogue 6).zipIdx do
    IO.println s!"{i},{t.w+1},{t.density},[{childText t}]"
