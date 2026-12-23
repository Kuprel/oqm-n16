import N16.Field.Defs

/-!
# Complex test functions

A complex test function is a pair of real ones, and the one-particle inner product extends to them.

Paper: Section 2.
-/

open VacuumBellSeparation Complex

namespace N16

/-- Real multiples of a real test function. -/
def rsmul (c : ℝ) (F : RealTestFunction) : RealTestFunction :=
  ⟨fun x => c * F.1 x, contDiff_const.mul F.2.1, F.2.2.mul_left⟩

/-- A complex test function, given by its real and imaginary parts. -/
abbrev CTest := RealTestFunction × RealTestFunction

/-- Complex conjugation. -/
def CTest.bar (F : CTest) : CTest := (F.1, rsmul (-1) F.2)

/-- `⟨κF, κF'⟩` for complex test functions, by sesquilinearity from the real ones. -/
noncomputable def ctInner (m : ℝ) (F F' : CTest) : ℂ :=
  oneParticleInner m F.1 F'.1 + oneParticleInner m F.2 F'.2
    + I * (oneParticleInner m F.1 F'.2 - oneParticleInner m F.2 F'.1)

end N16
