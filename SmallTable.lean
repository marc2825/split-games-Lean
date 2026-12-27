import Flags

/-! Decision tree for the table of Proposition 9.2. Its connection with
    the classification is proved in SmallProof. -/
namespace Squares.Small

def Flags.early (s : Flags) := s.b6 || s.b7 || s.b8 || s.b9 || s.b10 || s.b11 || s.b12 || s.b13 || s.b14

def Flags.topOK (s : Flags) : Bool :=
  if s.b16 then !s.b15 else
  if s.b15 then !s.b14 else
  if s.b14 then !s.b13 else
  if s.b13 then !s.b12 else
  if s.b12 then !s.b11 else
  if s.b11 then !s.b10 else
  if s.b10 then !s.b9 else
  if s.b9 then !s.b8 else
  if s.b8 then !s.b7 else
  if s.b7 then !s.b6 else false

def Flags.core (s : Flags) :=
  s.b5 && s.early && s.topOK

/-- Outcomes distinguish all three first failures and the three branches
    whose threshold set is the whole interval. -/
inductive Result where
  | fail2 | fail3 | fail4 | first | second | third
  deriving DecidableEq

open Result

def status (s : Flags) : Result :=
  if s.core then
    if s.b7 then
      if s.b6 || s.b8 then
        if s.b9 then fail2 else third
      else if s.b10 || s.b13 || s.b15 then fail2
      else if s.b9 || s.b11 || s.b16 then fail3
      else if s.b14 then fail4 else second
    else if s.b9 || s.b15 then fail2
    else if s.b13 then fail3 else first
  else fail2

/-- Binary sum over all choices for one coordinate. -/
def both (f : Bool → ℕ) := f false + f true

/-- Sum a function over the entire 12-dimensional Boolean cube. -/
def cube (f : Flags → ℕ) : ℕ :=
  both fun x5 => both fun x6 => both fun x7 => both fun x8 => both fun x9 => both fun x10 => both fun x11 => both fun x12 => both fun x13 => both fun x14 => both fun x15 => both fun x16 =>
    f ⟨x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16⟩

def count (v : Result) := cube fun s => if status s = v then 1 else 0

end Squares.Small
