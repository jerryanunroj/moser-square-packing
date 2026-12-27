import Moser.Packets

open Moser.Verify

def readBytes (s : IO.FS.Stream) (len : Nat) : IO ByteArray := do
  let mut b := ByteArray.empty
  while b.size < len do
    let t ← s.read (len - b.size).toUSize
    if t.isEmpty then break
    b := b ++ t
  return b

def replayPackets (st : Pool) : IO Unit := do
  let start ← IO.monoMsNow
  let input ← IO.getStdin
  let mut pool := st
  let mut offset := 0
  let mut total := 0
  let mut scheduled := 0
  let mut nextReport := 500000
  repeat
    let head ← readBytes input 8
    if head.isEmpty then break
    unless head.size == 8 do throw (IO.userError "partial packet header")
    let len := halfword head 0 + 65536 * halfword head 2
    let count := halfword head 4 + 65536 * halfword head 6
    unless 0 < len && len ≤ 16777216 do throw (IO.userError "invalid packet length")
    let b ← readBytes input len
    unless b.size == len do throw (IO.userError "partial packet")
    match submit pool ⟨count,b⟩ with
    | none => throw (IO.userError s!"proof rejected at or before packet {total+1}, byte {offset}")
    | some u => pool := u
    offset := offset + len
    total := total + 1
    if 0 < count && len ≥ 16384 then scheduled := scheduled + len
    if pool.stage.splits ≥ nextReport then
      IO.eprintln s!"{pool.stage.splits} splits, {pool.stage.leaves} leaves, {offset} bytes, {(← IO.monoMsNow)-start} ms"
      nextReport := nextReport + 500000
  let some result := finish pool
    | throw (IO.userError s!"proof rejected. Remaining goals {pool.stage.goals.length}, jobs {pool.jobs.length}")
  IO.eprintln s!"{total} packets, {scheduled} of {offset} bytes in worker jobs, {(← IO.monoMsNow)-start} ms"
  IO.println s!"ACCEPTED {result.splits} splits {result.leaves} leaves {result.supports} supporting rows"

def main : IO Unit := replayPackets initial
