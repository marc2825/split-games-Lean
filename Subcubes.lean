import SmallTable
namespace Squares.Small
open Result

/-- Count a subcube with the first 4 coordinates fixed. -/
def blockCount (r : Result) (x5 x6 x7 x8 : Bool) :=
  both fun x9 => both fun x10 => both fun x11 => both fun x12 => both fun x13 => both fun x14 => both fun x15 => both fun x16 =>
    if status ⟨x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16⟩ = r then 1 else 0

set_option Elab.async false
set_option maxHeartbeats 2200000

/-- Counts with inclusion bits 0000 at lengths 5 through 8. -/
theorem part0000 (r : Result) :
    blockCount r false false false false =
      if r = fail2 then 256 else 0 := by
  cases r <;> decide +kernel

/-- Counts with inclusion bits 0001 at lengths 5 through 8. -/
theorem part0001 (r : Result) :
    blockCount r false false false true =
      if r = fail2 then 256 else 0 := by
  cases r <;> decide +kernel

/-- Counts with inclusion bits 0010 at lengths 5 through 8. -/
theorem part0010 (r : Result) :
    blockCount r false false true false =
      if r = fail2 then 256 else 0 := by
  cases r <;> decide +kernel

/-- Counts with inclusion bits 0011 at lengths 5 through 8. -/
theorem part0011 (r : Result) :
    blockCount r false false true true =
      if r = fail2 then 256 else 0 := by
  cases r <;> decide +kernel

/-- Counts with inclusion bits 0100 at lengths 5 through 8. -/
theorem part0100 (r : Result) :
    blockCount r false true false false =
      if r = fail2 then 256 else 0 := by
  cases r <;> decide +kernel

/-- Counts with inclusion bits 0101 at lengths 5 through 8. -/
theorem part0101 (r : Result) :
    blockCount r false true false true =
      if r = fail2 then 256 else 0 := by
  cases r <;> decide +kernel

/-- Counts with inclusion bits 0110 at lengths 5 through 8. -/
theorem part0110 (r : Result) :
    blockCount r false true true false =
      if r = fail2 then 256 else 0 := by
  cases r <;> decide +kernel

/-- Counts with inclusion bits 0111 at lengths 5 through 8. -/
theorem part0111 (r : Result) :
    blockCount r false true true true =
      if r = fail2 then 256 else 0 := by
  cases r <;> decide +kernel

/-- Counts with inclusion bits 1000 at lengths 5 through 8. -/
theorem part1000 (r : Result) :
    blockCount r true false false false =
      if r = fail2 then 209 else if r = fail3 then 20 else if r = first then 27 else 0 := by
  cases r <;> decide +kernel

/-- Counts with inclusion bits 1001 at lengths 5 through 8. -/
theorem part1001 (r : Result) :
    blockCount r true false false true =
      if r = fail2 then 207 else if r = fail3 then 20 else if r = first then 29 else 0 := by
  cases r <;> decide +kernel

/-- Counts with inclusion bits 1010 at lengths 5 through 8. -/
theorem part1010 (r : Result) :
    blockCount r true false true false =
      if r = fail2 then 226 else if r = fail3 then 26 else if r = fail4 then 2 else if r = second then 2 else 0 := by
  cases r <;> decide +kernel

/-- Counts with inclusion bits 1011 at lengths 5 through 8. -/
theorem part1011 (r : Result) :
    blockCount r true false true true =
      if r = fail2 then 192 else if r = third then 64 else 0 := by
  cases r <;> decide +kernel

/-- Counts with inclusion bits 1100 at lengths 5 through 8. -/
theorem part1100 (r : Result) :
    blockCount r true true false false =
      if r = fail2 then 208 else if r = fail3 then 20 else if r = first then 28 else 0 := by
  cases r <;> decide +kernel

/-- Counts with inclusion bits 1101 at lengths 5 through 8. -/
theorem part1101 (r : Result) :
    blockCount r true true false true =
      if r = fail2 then 207 else if r = fail3 then 20 else if r = first then 29 else 0 := by
  cases r <;> decide +kernel

/-- Counts with inclusion bits 1110 at lengths 5 through 8. -/
theorem part1110 (r : Result) :
    blockCount r true true true false =
      if r = fail2 then 192 else if r = third then 64 else 0 := by
  cases r <;> decide +kernel

/-- Counts with inclusion bits 1111 at lengths 5 through 8. -/
theorem part1111 (r : Result) :
    blockCount r true true true true =
      if r = fail2 then 192 else if r = third then 64 else 0 := by
  cases r <;> decide +kernel


end Squares.Small
