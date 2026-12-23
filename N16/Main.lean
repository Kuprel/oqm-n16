import N16.Violation.GoodModes
import N16.Regions.Commute
import N16.Field.Existence

/-!
# Main theorems: the vacuum violates CHSH at every separation

`bellCorrelation V O₁ O₂` is the vacuum Bell correlation of the free field of mass `m` for the
regions `O₁, O₂`; the CHSH inequality is `bellCorrelation V O₁ O₂ ≤ 1`.

Paper: Sections 1 and 6.
-/

open scoped ComplexConjugate InnerProductSpace
open VacuumBellSeparation Complex

namespace N16

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The vacuum Bell correlation `sup ½ |⟨Ω, (A₀(B₀ + B₁) + A₁(B₀ - B₁)) Ω⟩|` over self-adjoint
contractions `A₀, A₁ ∈ 𝔄(O₁)`, `B₀, B₁ ∈ 𝔄(O₂)`. -/
noncomputable def bellCorrelation {m : ℝ} (V : FreeFieldVacuum m H) (O₁ O₂ : Set Spacetime) : ℝ :=
  sSup {v : ℝ | ∃ A₀ A₁ B₀ B₁ : H →L[ℂ] H,
    A₀ ∈ localAlgebra V O₁ ∧ A₁ ∈ localAlgebra V O₁ ∧
    B₀ ∈ localAlgebra V O₂ ∧ B₁ ∈ localAlgebra V O₂ ∧
    IsSelfAdjoint A₀ ∧ IsSelfAdjoint A₁ ∧ IsSelfAdjoint B₀ ∧ IsSelfAdjoint B₁ ∧
    ‖A₀‖ ≤ 1 ∧ ‖A₁‖ ≤ 1 ∧ ‖B₀‖ ≤ 1 ∧ ‖B₁‖ ≤ 1 ∧
    v = (1 / 2 : ℝ) * ‖⟪V.vacuum, (A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)) V.vacuum⟫_ℂ‖}

/-- Good test functions give observables that violate the CHSH inequality. -/
theorem Good.violates {m : ℝ} (hm : 0 < m) (V : FreeFieldVacuum m H) {Fa Fb Fc : CTest}
    (hF : Good m Fa Fb Fc) {O₁ O₂ : Set Spacetime}
    (ha : tsupport Fa.1.1 ⊆ O₁ ∧ tsupport Fa.2.1 ⊆ O₁)
    (hb : tsupport Fb.1.1 ⊆ O₂ ∧ tsupport Fb.2.1 ⊆ O₂)
    (hc : tsupport Fc.1.1 ⊆ O₂ ∧ tsupport Fc.2.1 ⊆ O₂) :
    ∃ A₀ A₁ B₀ B₁ : H →L[ℂ] H,
      A₀ ∈ localAlgebra V O₁ ∧ A₁ ∈ localAlgebra V O₁ ∧
      B₀ ∈ localAlgebra V O₂ ∧ B₁ ∈ localAlgebra V O₂ ∧
      IsSelfAdjoint A₀ ∧ IsSelfAdjoint A₁ ∧ IsSelfAdjoint B₀ ∧ IsSelfAdjoint B₁ ∧
      ‖A₀‖ ≤ 1 ∧ ‖A₁‖ ≤ 1 ∧ ‖B₀‖ ≤ 1 ∧ ‖B₁‖ ≤ 1 ∧
      2 < (⟪V.vacuum, (A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)) V.vacuum⟫_ℂ).re := by
  obtain ⟨pa, qa, pb, qb, pc, qc, Tb, Tc, α, β, ga, gb, gc, b1, b2, b3, b4, c1, c2, c3, c4, m1, m2,
    hβ, hv⟩ := hF
  have nn : ∀ {F : CTest} {p q : ℝ}, GaugeMode m F p q → 0 ≤ p / (q - p) := fun g =>
    div_nonneg (g.nonneg hm) (sub_pos.mpr g.lt).le
  obtain ⟨A₀, A₁, B₀, B₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hval⟩ :=
    chsh_of_modes (weylMode_of_gauge V hm ga) (weylMode_of_gauge V hm gb)
        (weylMode_of_gauge V hm gc)
      V.vacuum V.vacuum_norm (localAlgebra V O₁) (localAlgebra V O₂)
      (modeOp_mem V ha.1 ha.2 _) (modeOp_mem V hb.1 hb.2 _) (modeOp_mem V hc.1 hc.2 _)
      (nn ga) (nn gb) (nn gc) m1 m2 (jointGauss_of_gauge V hm ga gb b1 b2 b3 b4)
      (jointGauss_of_gauge V hm ga gc c1 c2 c3 c4) α β hβ
  refine ⟨A₀, A₁, B₀, B₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_⟩
  rw [hval, ofReal_re]; exact hv

lemma Good.mv {m : ℝ} {Fa Fb Fc : CTest} (hF : Good m Fa Fb Fc) (L : E3 ≃ₗᵢ[ℝ] E3)
    (a : Spacetime) : Good m (Fa.mv L a) (Fb.mv L a) (Fc.mv L a) := by
  obtain ⟨pa, qa, pb, qb, pc, qc, Tb, Tc, α, β, ga, gb, gc, h⟩ := hF
  have g : ∀ {F : CTest} {p q : ℝ}, GaugeMode m F p q → GaugeMode m (F.mv L a) p q := fun g =>
    ⟨by rw [ctInner_mv]; exact g.pp, by rw [CTest.mv_bar, ctInner_mv]; exact g.qq,
      by rw [CTest.mv_bar, ctInner_mv]; exact g.pq, g.lt⟩
  refine ⟨pa, qa, pb, qb, pc, qc, Tb, Tc, α, β, g ga, g gb, g gc, ?_⟩
  simp only [CTest.mv_bar, ctInner_mv]
  exact h

lemma chsh_norm_le {A₀ A₁ B₀ B₁ : H →L[ℂ] H} {Ω : H} (hΩ : ‖Ω‖ = 1) (h1 : ‖A₀‖ ≤ 1) (h2 : ‖A₁‖ ≤ 1)
    (h3 : ‖B₀‖ ≤ 1) (h4 : ‖B₁‖ ≤ 1) :
    ‖⟪Ω, (A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)) Ω⟫_ℂ‖ ≤ 4 := by
  have e1 : ‖A₀ * (B₀ + B₁)‖ ≤ 1 * (1 + 1) := (norm_mul_le _ _).trans
    (mul_le_mul h1 ((norm_add_le _ _).trans (add_le_add h3 h4)) (norm_nonneg _) zero_le_one)
  have e2 : ‖A₁ * (B₀ - B₁)‖ ≤ 1 * (1 + 1) := (norm_mul_le _ _).trans
    (mul_le_mul h2 ((norm_sub_le _ _).trans (add_le_add h3 h4)) (norm_nonneg _) zero_le_one)
  have e3 : ‖A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)‖ ≤ 4 := (norm_add_le _ _).trans (by linarith)
  calc _ ≤ ‖Ω‖ * ‖(A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)) Ω‖ := norm_inner_le_norm _ _
    _ ≤ ‖Ω‖ * (‖A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)‖ * ‖Ω‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ 4 := by rw [hΩ]; linarith

/-- Observables with a CHSH value above two make the Bell correlation larger than one. -/
lemma one_lt_bellCorrelation {m : ℝ} (V : FreeFieldVacuum m H) {O₁ O₂ : Set Spacetime}
    (h : ∃ A₀ A₁ B₀ B₁ : H →L[ℂ] H,
      A₀ ∈ localAlgebra V O₁ ∧ A₁ ∈ localAlgebra V O₁ ∧
      B₀ ∈ localAlgebra V O₂ ∧ B₁ ∈ localAlgebra V O₂ ∧
      IsSelfAdjoint A₀ ∧ IsSelfAdjoint A₁ ∧ IsSelfAdjoint B₀ ∧ IsSelfAdjoint B₁ ∧
      ‖A₀‖ ≤ 1 ∧ ‖A₁‖ ≤ 1 ∧ ‖B₀‖ ≤ 1 ∧ ‖B₁‖ ≤ 1 ∧
      2 < (⟪V.vacuum, (A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)) V.vacuum⟫_ℂ).re) :
    1 < bellCorrelation V O₁ O₂ := by
  obtain ⟨A₀, A₁, B₀, B₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hv⟩ := h
  have hb : BddAbove {v : ℝ | ∃ A₀ A₁ B₀ B₁ : H →L[ℂ] H,
      A₀ ∈ localAlgebra V O₁ ∧ A₁ ∈ localAlgebra V O₁ ∧
      B₀ ∈ localAlgebra V O₂ ∧ B₁ ∈ localAlgebra V O₂ ∧
      IsSelfAdjoint A₀ ∧ IsSelfAdjoint A₁ ∧ IsSelfAdjoint B₀ ∧ IsSelfAdjoint B₁ ∧
      ‖A₀‖ ≤ 1 ∧ ‖A₁‖ ≤ 1 ∧ ‖B₀‖ ≤ 1 ∧ ‖B₁‖ ≤ 1 ∧
      v = (1 / 2 : ℝ) * ‖⟪V.vacuum, (A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)) V.vacuum⟫_ℂ‖} := by
    refine ⟨2, ?_⟩
    rintro v ⟨A₀, A₁, B₀, B₁, -, -, -, -, -, -, -, -, n1, n2, n3, n4, rfl⟩
    have := chsh_norm_le V.vacuum_norm n1 n2 n3 n4
    linarith
  refine lt_of_lt_of_le ?_ (le_csSup hb ⟨A₀, A₁, B₀, B₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, rfl⟩)
  have := (le_abs_self _).trans (abs_re_le_norm
    ⟪V.vacuum, (A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)) V.vacuum⟫_ℂ)
  linarith

/-- **Theorem 1 (wedges).** For every mass `m > 0`, every distance `d > 0` and every vacuum Weyl
system of the free field, there are self-adjoint contractions `A₀, A₁` in the algebra of the left
wedge and `B₀, B₁` in the algebra of the right wedge at distance `d` that violate the CHSH
inequality in the vacuum. -/
theorem wedge_violation {m d : ℝ} (hm : 0 < m) (hd : 0 < d) (V : FreeFieldVacuum m H) :
    ∃ A₀ A₁ B₀ B₁ : H →L[ℂ] H,
      A₀ ∈ localAlgebra V leftWedge ∧ A₁ ∈ localAlgebra V leftWedge ∧
      B₀ ∈ localAlgebra V (rightWedge d) ∧ B₁ ∈ localAlgebra V (rightWedge d) ∧
      IsSelfAdjoint A₀ ∧ IsSelfAdjoint A₁ ∧ IsSelfAdjoint B₀ ∧ IsSelfAdjoint B₁ ∧
      ‖A₀‖ ≤ 1 ∧ ‖A₁‖ ≤ 1 ∧ ‖B₀‖ ≤ 1 ∧ ‖B₁‖ ≤ 1 ∧
      2 < (⟪V.vacuum, (A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)) V.vacuum⟫_ℂ).re := by
  obtain ⟨Fa, Fb, Fc, hF, ha, hb, hc⟩ := exists_good hm hd
  exact hF.violates hm V ha hb hc

/-- Theorem 1 in terms of the Bell correlation. -/
theorem one_lt_bellCorrelation_wedges {m d : ℝ} (hm : 0 < m) (hd : 0 < d)
    (V : FreeFieldVacuum m H) : 1 < bellCorrelation V leftWedge (rightWedge d) :=
  one_lt_bellCorrelation V (wedge_violation hm hd V)

/-- Good test functions with supports in double cones of any sufficiently large radius `R` with
centres at equal times and at distance `2R + d`. -/
theorem exists_good_doubleCones {m d : ℝ} (hm : 0 < m) (hd : 0 < d) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ (t : ℝ) (x y : EuclideanSpace ℝ (Fin 3)),
      dist x y = 2 * R + d → ∃ Fa Fb Fc : CTest, Good m Fa Fb Fc ∧
        (tsupport Fa.1.1 ⊆ doubleCone (t, x) R ∧ tsupport Fa.2.1 ⊆ doubleCone (t, x) R) ∧
        (tsupport Fb.1.1 ⊆ doubleCone (t, y) R ∧ tsupport Fb.2.1 ⊆ doubleCone (t, y) R) ∧
        (tsupport Fc.1.1 ⊆ doubleCone (t, y) R ∧ tsupport Fc.2.1 ⊆ doubleCone (t, y) R) := by
  obtain ⟨Fa, Fb, Fc, hF, ha, hb, hc⟩ := exists_good hm hd
  have left : ∀ F : RealTestFunction, tsupport F.1 ⊆ leftWedge → ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ R, R₀ ≤ R → tsupport F.1 ⊆ doubleCone (0, (-R) • e₁) R := fun F h => by
    obtain ⟨R₀, h0, h1⟩ := compact_subset_doubleCone (s := -1) (e := 0) (Or.inr rfl) F.2.2
      (fun x hx => by have : x.2 0 < -|x.1| := h hx; linarith)
    exact ⟨R₀, h0, fun R hR => by simpa using h1 R hR⟩
  have right : ∀ F : RealTestFunction, tsupport F.1 ⊆ rightWedge d → ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ R, R₀ ≤ R → tsupport F.1 ⊆ doubleCone (0, (d + R) • e₁) R := fun F h => by
    obtain ⟨R₀, h0, h1⟩ := compact_subset_doubleCone (s := 1) (e := d) (Or.inl rfl) F.2.2
      (fun x hx => by have : d + |x.1| < x.2 0 := h hx; linarith)
    exact ⟨R₀, h0, fun R hR => by simpa using h1 R hR⟩
  obtain ⟨r1, p1, s1⟩ := left _ ha.1
  obtain ⟨r2, p2, s2⟩ := left _ ha.2
  obtain ⟨r3, p3, s3⟩ := right _ hb.1
  obtain ⟨r4, p4, s4⟩ := right _ hb.2
  obtain ⟨r5, p5, s5⟩ := right _ hc.1
  obtain ⟨r6, p6, s6⟩ := right _ hc.2
  refine ⟨r1 + r2 + r3 + r4 + r5 + r6, by positivity, fun R hR t x y hxy => ?_⟩
  obtain ⟨L, a, hx, hy⟩ := exists_motion (by linarith) hxy t
  have moved : ∀ {F : RealTestFunction} {c : Spacetime}, tsupport F.1 ⊆ doubleCone c R →
      tsupport (N16.mv L a F).1 ⊆ doubleCone (motion L a c) R := fun {F c} h => by
    rw [← motionInv_doubleCone]
    exact (tsupport_mv L a F).trans (Set.preimage_mono h)
  rw [← hx, ← hy]
  exact ⟨Fa.mv L a, Fb.mv L a, Fc.mv L a, hF.mv L a,
    ⟨moved (s1 R (by linarith)), moved (s2 R (by linarith))⟩,
    ⟨moved (s3 R (by linarith)), moved (s4 R (by linarith))⟩,
    ⟨moved (s5 R (by linarith)), moved (s6 R (by linarith))⟩⟩

/-- **Corollary 2 (large double cones).** For all `m, d > 0` there is a radius `R₀` such that for
every `R ≥ R₀` the vacuum violates the CHSH inequality for any two double cones of radius `R` with
centres at equal times and at distance `2R + d`, so that the distance between the double cones
is `d`. The radius `R₀` does not depend on the vacuum Weyl system. -/
theorem one_lt_bellCorrelation_doubleCones {m d : ℝ} (hm : 0 < m) (hd : 0 < d) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ (t : ℝ) (x y : EuclideanSpace ℝ (Fin 3)),
      dist x y = 2 * R + d →
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (V : FreeFieldVacuum m H),
        1 < bellCorrelation V (doubleCone (t, x) R) (doubleCone (t, y) R) := by
  obtain ⟨R₀, h0, h⟩ := exists_good_doubleCones hm hd
  refine ⟨R₀, h0, fun R hR t x y hxy H _ _ _ V => ?_⟩
  obtain ⟨Fa, Fb, Fc, hF, ha, hb, hc⟩ := h R hR t x y hxy
  exact one_lt_bellCorrelation V (hF.violates hm V ha hb hc)

/-- **Summary: the answer to the problem.** For every mass `m > 0`:
a vacuum Weyl system of the free field exists; and in every such system
(1) the vacuum Bell correlation of two opposite wedges exceeds one at every distance `d > 0`;
(2) for every `d > 0` it exceeds one for all double cones of sufficiently large equal radius at
distance `d`, in every spatial direction; and
(3) the algebras in question commute. -/
theorem vacuum_bell_correlations (m : ℝ) (hm : 0 < m) :
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      Nonempty (FreeFieldVacuum m H)) ∧
    ∀ d : ℝ, 0 < d → ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (V : FreeFieldVacuum m H) (O₁ O₂ : Set Spacetime),
        ((O₁ = leftWedge ∧ O₂ = rightWedge d) ∨
          ∃ (R t : ℝ) (x y : EuclideanSpace ℝ (Fin 3)), R₀ ≤ R ∧ dist x y = 2 * R + d ∧
            O₁ = doubleCone (t, x) R ∧ O₂ = doubleCone (t, y) R) →
        1 < bellCorrelation V O₁ O₂ ∧
        (∀ A ∈ localAlgebra V O₁, ∀ B ∈ localAlgebra V O₂, Commute A B) := by
  refine ⟨freeFieldVacuum_exists m hm, fun d hd => ?_⟩
  obtain ⟨R₀, h0, hR⟩ := one_lt_bellCorrelation_doubleCones.{u} hm hd
  refine ⟨R₀, h0, fun H _ _ _ V O₁ O₂ h => ?_⟩
  have both : 1 < bellCorrelation V O₁ O₂ ∧ WedgeSeparated d O₁ O₂ := by
    rcases h with ⟨rfl, rfl⟩ | ⟨R, t, x, y, h1, h2, rfl, rfl⟩
    · exact ⟨one_lt_bellCorrelation_wedges hm hd V, wedgeSeparated_wedges d⟩
    · exact ⟨hR R h1 t x y h2 H V, wedgeSeparated_doubleCones (by linarith) h2 t⟩
  exact ⟨both.1, fun A hA B hB => localAlgebra_commute hm V hd.le both.2 hA hB⟩

end N16
