import Lean

/- Run the standard Lean frontend a command at a time. Keep its environment,
   scopes and parser state. Report diagnostics before discarding metadata. -/
open Lean Elab

private def report (msgs : MessageLog) : IO Unit := do
  for msg in msgs.toList do
    if msg.severity != .warning then IO.println (← msg.toString)
  if msgs.hasErrors then throw <| IO.userError "Lean rejected this input"

unsafe def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "Pass one Lean file"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let ctx := Parser.mkInputContext (← IO.FS.readFile path) path
  let (header, ps, msgs) ← Parser.parseHeader ctx
  let opts := Elab.async.set {} false
  let (env, msgs) ← processHeader header opts msgs ctx
  report msgs
  let mut st : Frontend.State := {
    commandState := Command.mkState (env.setMainModule `ReplayCertificate) {} opts
    parserState := ps, cmdPos := 0 }
  let mut i := 0
  repeat
    let (done, next) ← (Frontend.processCommand.run { inputCtx := ctx }).run st
    let cs := next.commandState
    report cs.messages
    for task in cs.snapshotTasks do
      for snap in task.get.getAll do report snap.diagnostics.msgLog
    st := { next with commands := #[], commandState := {cs with snapshotTasks := #[], messages := {}, infoState := {}, traceState := {}} }
    i := i+1
    if i % 100 == 0 then
      IO.eprintln s!"Checked {i} commands up to line {(ctx.fileMap.toPosition st.parserState.pos).line}"
    if done then break
  IO.eprintln s!"Checked {i} commands"
