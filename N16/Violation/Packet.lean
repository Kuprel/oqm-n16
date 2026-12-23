import N16.Field.TestFunctions

/-!
# Wave packets: definitions

A packet is a complex test function written in boost coordinates around an edge `x¹ = e`:
at the point `x⁰ = -σ y sinh s`, `x¹ = e + σ y cosh s` (`y > 0`) its value is
`G s * η y * ζ (x², x³) / y`.
It lives in the right wedge of the edge for `σ = 1` and in the left wedge for `σ = -1`.
With the momentum `p¹ = -μ(k) sinh θ` its one-particle wave function is `Packet.amp`.

Paper: Section 4.
-/

open scoped ComplexConjugate ContDiff
open VacuumBellSeparation Complex MeasureTheory

namespace N16

/-- Data of a packet. -/
structure Packet where
  σ : ℝ
  hσ : σ = 1 ∨ σ = -1
  e : ℝ
  G : ℝ → ℂ
  hG : ContDiff ℝ ∞ G
  hG' : HasCompactSupport G
  η : ℝ → ℝ
  hη : ContDiff ℝ ∞ η
  hη' : HasCompactSupport η
  hη0 : tsupport η ⊆ Set.Ioi 0
  ζ : ℝ × ℝ → ℂ
  hζ : ContDiff ℝ ∞ ζ
  hζ' : HasCompactSupport ζ

/-- The complex conjugate packet. -/
noncomputable def Packet.bar (P : Packet) : Packet :=
  { P with
    G := fun s => conj (P.G s)
    hG := Complex.conjCLE.contDiff.comp P.hG
    hG' := P.hG'.comp_left (g := conj) (map_zero _)
    ζ := fun z => conj (P.ζ z)
    hζ := Complex.conjCLE.contDiff.comp P.hζ
    hζ' := P.hζ'.comp_left (g := conj) (map_zero _) }

/-- The mass of the momentum shell at transverse momentum `k`. -/
noncomputable def mu (m : ℝ) (k : ℝ × ℝ) : ℝ := Real.sqrt (m ^ 2 + (k.1 ^ 2 + k.2 ^ 2))

/-- `∫ η(y) e^{iqy} dy`. -/
noncomputable def lap (η : ℝ → ℝ) (q : ℂ) : ℂ := ∫ y : ℝ, (η y : ℂ) * cexp (I * q * y)

/-- The transverse Fourier transform `∫ ζ(z) e^{-ik·z} d²z`. -/
noncomputable def zhat (ζ : ℝ × ℝ → ℂ) (k : ℝ × ℝ) : ℂ :=
  ∫ z : ℝ × ℝ, ζ z * cexp (-(I * ((k.1 * z.1 + k.2 * z.2 : ℝ) : ℂ)))

/-- The rapidity profile. -/
noncomputable def Packet.wave (P : Packet) (μ θ : ℝ) : ℂ :=
  ∫ s : ℝ, P.G s * lap P.η ((P.σ * μ * Real.sinh (θ - s) : ℝ) : ℂ)

/-- The one-particle wave function of a packet in the variables `k`, `θ`. -/
noncomputable def Packet.amp (P : Packet) (m : ℝ) (k : ℝ × ℝ) (θ : ℝ) : ℂ :=
  zhat P.ζ k * cexp (I * ((P.e * mu m k * Real.sinh θ : ℝ) : ℂ)) * P.wave (mu m k) θ

/-- The inner product of two packets in the variables `k`, `θ`. -/
noncomputable def ampInner (m : ℝ) (P P' : Packet) : ℂ :=
  ((1 / (2 * (2 * Real.pi) ^ 3) : ℝ) : ℂ) * ∫ k : ℝ × ℝ, ∫ θ : ℝ, conj (P.amp m k θ) * P'.amp m k θ

/-- The value at `x` of the complex test function of a packet. -/
noncomputable def Packet.val (P : Packet) (x : Spacetime) : ℂ :=
  let v := P.σ * (x.2 0 - P.e)
  let y := Real.sqrt (v ^ 2 - x.1 ^ 2)
  if |x.1| < v then
    P.G (P.σ * (Real.log ((v - x.1) / (v + x.1)) / 2)) * (P.η y : ℂ) * P.ζ (x.2 1, x.2 2) / (y : ℂ)
  else 0

end N16
