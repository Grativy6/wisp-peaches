import Packing

/- Wispy PEACHES 03. One frame records A, B and C for all four labeled
   inputs. A film keeps one frame per write, including silent writes. -/
namespace Wisp.Films
open Cell

abbrev D := Fin 18
abbrev Frame := Nat × Nat × Nat
def opening : Frame := (12, 10, 0)

def readCell (s : Frame) : Cell → Nat
  | a => s.1
  | b => s.2.1
  | c => s.2.2

def advance (s : Frame) (i : D) : Frame :=
  let g := gate i
  let r := (readCell s g.lhs &&& readCell s g.rhs) ^^^ 15
  match g.dst with
  | a => (r, s.2.1, s.2.2)
  | b => (s.1, r, s.2.2)
  | c => (s.1, s.2.1, r)

def bump (t : Frame) : List (Frame × Nat) → List (Frame × Nat)
  | [] => [(t,1)]
  | (f,n) :: l => if t == f then (f,n+1) :: l else (f,n) :: bump t l

def groupFrames : List Frame → List (Frame × Nat)
  | [] => []
  | t :: ts => bump t (groupFrames ts)

def children (s : Frame) := groupFrames ((List.finRange 18).map (advance s))

def countFilms (solo : Bool) : Nat → Frame → Nat
  | 0, _ => 1
  | k+1, s => ((children s).map fun e =>
      if solo && e.2 != 1 then 0 else countFilms solo k e.1).sum

def most : Nat → Frame → Nat
  | 0, _ => 1
  | k+1, s => ((children s).map fun e => e.2 * most k e.1).foldr max 0

end Wisp.Films
