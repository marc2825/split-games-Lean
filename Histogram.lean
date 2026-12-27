import Subcubes
namespace Squares.Small
open Result
set_option Elab.async false

/-- Split the 12 binary sums along their first 4 coordinates. -/
theorem divideCount (r : Result) :
    count r = both fun x5 => both fun x6 => both fun x7 => both fun x8 =>
      blockCount r x5 x6 x7 x8 := by unfold count cube blockCount; rfl

/-- The complete histogram of the decision tree. -/
theorem histogram :
    count fail2 = 3681 ∧ count fail3 = 106 ∧ count fail4 = 2 ∧
    count first = 113 ∧ count second = 2 ∧ count third = 192 := by
  have hist (r : Result) : count r = (if r = fail2 then 3681 else if r = fail3 then 106 else if r = fail4 then 2 else if r = first then 113 else if r = second then 2 else 192) := by
    rw [divideCount]
    simp only [both]
    simp only [part0000,part0001,part0010,part0011,part0100,part0101,part0110,part0111,part1000,part1001,part1010,part1011,part1100,part1101,part1110,part1111]
    cases r <;> decide
  simp only [hist]
  decide

end Squares.Small
