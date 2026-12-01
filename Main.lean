/-
`paccheck`: checks a PAC proof in pacheck's format with PacCheck's verified
checker, as a drop-in for pacheck (same arguments, same exit codes).
-/
import PacCheck.Pacheck

open PacCheck

def usage : String :=
  "usage: paccheck [-e] <input> <proof> [<target>]

Checks a PAC proof in pacheck's format.  The rules are checked by PacCheck's
checker, whose soundness is proved in Lean (PacCheck.verdict_sound).

options:
  -e | --use-exponents  variables are ordinary indeterminates, not Boolean
                        (x*x is not x), and may carry exponents (x^3), as in
                        pacheck 1 (PacCheck.verdict_sound_ring)

exit codes:
  0  every rule checks, and the target is inferred (if a target is given)
  1  a rule is incorrect, a file does not parse, or a file cannot be read
  2  every rule checks, but the target is not inferred"

/-- Replays the steps like `checkSteps` and returns the first that fails, and
    why.  It only says *which* step is wrong, after `verdict` found that one is;
    the verdict itself is the verified checker's. -/
def firstFailure (boolean : Bool) (env : Array (Option Poly)) :
    List Step → Option (Step × String)
  | [] => none
  | s :: rest =>
    match evalCombo boolean env s.summands with
    | none => some (s, "cites a polynomial that was never established")
    | some v =>
      if s.idx ≥ env.size then some (s, "index out of range")
      else if stepEq boolean v s.concl then
        firstFailure boolean (env.set! s.idx (some s.concl)) rest
      else some (s, "the linear combination does not equal the conclusion")

/-- `verdict` as an action, so that it runs between the two clock readings
    instead of where the compiler would move it, at its first use. -/
@[noinline] def runVerdict (pc : Cert) : IO Verdict := pure (verdict pc)

def seconds (ms : Nat) : String :=
  let cs := (ms + 5) / 10
  s!"{cs / 100}.{if cs % 100 < 10 then "0" else ""}{cs % 100} s"

def checkFiles (exponents : Bool) (inp prf : String) (tgt : Option String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let input ← IO.FS.readFile inp
  let proof ← IO.FS.readFile prf
  let target ← tgt.mapM IO.FS.readFile
  match parsePacheckWith (inp, prf, tgt.getD "") input proof target exponents with
  | .error e =>
    IO.eprintln s!"paccheck: parse error in {e}"
    return 1
  | .ok pf =>
    let t1 ← IO.monoMsNow
    if exponents then
      IO.println "c variables are not Boolean (-e)"
    IO.println s!"c read {pf.cert.axioms.length} polynomials, {pf.cert.steps.length} rules, {pf.names.size} variables ({seconds (t1 - t0)})"
    let v ← runVerdict pf.cert
    let t2 ← IO.monoMsNow
    IO.println s!"c checked ({seconds (t2 - t1)})"
    match v, tgt with
    | .incorrect, _ =>
      if let some (s, why) := firstFailure pf.cert.boolean (initEnv pf.cert) pf.cert.steps then
        IO.println s!"c rule {s.idx}: {why}"
      IO.println "s INCORRECT"
      return 1
    | _, none =>
      IO.println "s RULES CHECKED"
      return 0
    | .notInferred, some _ =>
      IO.println "s TARGET NOT INFERRED"
      return 2
    | .checked, some _ =>
      IO.println "s TARGET CHECKED"
      return 0

def run (exponents : Bool) (inp prf : String) (tgt : Option String) : IO UInt32 := do
  try checkFiles exponents inp prf tgt
  catch e =>
    IO.eprintln s!"paccheck: {e}"
    return (1 : UInt32)

def main (args : List String) : IO UInt32 := do
  if args.any (fun a => a == "-h" || a == "--help") then
    IO.println usage
    return 0
  let (opts, files) := args.partition (·.startsWith "-")
  if let some o := opts.find? (fun o => o != "-e" && o != "--use-exponents") then
    IO.eprintln s!"paccheck: unknown option '{o}'\n\n{usage}"
    return 1
  let exponents := !opts.isEmpty
  match files with
  | [inp, prf] => run exponents inp prf none
  | [inp, prf, tgt] => run exponents inp prf (some tgt)
  | _ => IO.eprintln usage; return 1
