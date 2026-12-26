import LeanFormalizations
import Lean

open Lean

-- Consume one fully qualified name per line. CSV contents never become Lean code.
run_cmd do
  let env ← getEnv
  let some path ← IO.getEnv "BOOK_DECLARATIONS" | throwError "missing BOOK_DECLARATIONS"
  let names ← IO.FS.lines path
  for n in names do
    unless env.contains n.toName do
      throwError "Unknown ledger declaration {n}"
