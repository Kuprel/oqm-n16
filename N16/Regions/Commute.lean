import N16.Field.Motion
import N16.Violation.Modes
import N16.Regions.Locality

/-!
# Regions separated by a wedge, commuting algebras, and large double cones

Two regions are separated at distance `d` if a motion takes them into the two wedges at distance
    `d`.
Their algebras commute, and a compact set in a wedge lies in every large double cone at its edge.

Paper: Sections 6 and 7.
-/

open scoped ComplexConjugate InnerProductSpace
open VacuumBellSeparation Complex

namespace N16

/-- After a Euclidean motion and a time translation, `O₁` lies in the left wedge and `O₂` in the
right wedge at distance `d`. -/
def WedgeSeparated (d : ℝ) (O₁ O₂ : Set Spacetime) : Prop :=
  ∃ (L : E3 ≃ₗᵢ[ℝ] E3) (a : Spacetime),
    O₁ ⊆ motionInv L a ⁻¹' leftWedge ∧ O₂ ⊆ motionInv L a ⁻¹' rightWedge d

lemma motionInv_refl (t : ℝ) (x : Spacetime) :
    motionInv (LinearIsometryEquiv.refl ℝ E3) (t, 0) x = (x.1 - t, x.2) :=
  Prod.ext rfl (sub_zero x.2)

lemma wedgeSeparated_wedges (d : ℝ) : WedgeSeparated d leftWedge (rightWedge d) := by
  have e : motionInv (LinearIsometryEquiv.refl ℝ E3) (0, 0) = id := by
    funext x; rw [motionInv_refl, sub_zero]; rfl
  exact ⟨LinearIsometryEquiv.refl ℝ E3, (0, 0), by rw [e]; exact subset_rfl,
    by rw [e]; exact subset_rfl⟩

lemma e₁_zero : (e₁ : E3) 0 = 1 := by simp [e₁]

lemma inner_e₁ (z : E3) : ⟪z, e₁⟫_ℝ = z 0 := by simp [e₁, EuclideanSpace.inner_single_right]

lemma abs_coord_le (z : E3) : |z 0| ≤ ‖z‖ := by
  simpa using PiLp.norm_apply_le z 0

/-- A motion that takes the axis through `0` and `e₁` to the axis through `x` and `y`. -/
lemma exists_motion {R d : ℝ} (hRd : 0 < 2 * R + d) {x y : E3} (h : dist x y = 2 * R + d) (t : ℝ) :
    ∃ (L : E3 ≃ₗᵢ[ℝ] E3) (a : Spacetime), motion L a (0, (-R) • e₁) = (t, x) ∧
      motion L a (0, (d + R) • e₁) = (t, y) := by
  set u : E3 := (2 * R + d)⁻¹ • (y - x) with hu
  have hyx : ‖y - x‖ = 2 * R + d := by rw [← dist_eq_norm, dist_comm, h]
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, hyx, norm_inv, Real.norm_of_nonneg hRd.le, inv_mul_cancel₀ hRd.ne']
  have he : ‖e₁‖ = 1 := by simp [e₁]
  have hL := Submodule.reflection_sub (v := e₁) (w := u) (by rw [he, hun])
  refine ⟨(ℝ ∙ (e₁ - u))ᗮ.reflection, (t, x + R • u), ?_, ?_⟩
  · simp only [motion, map_smul, hL, zero_add]
    refine Prod.ext rfl ?_
    simp only; module
  · simp only [motion, map_smul, hL, zero_add]
    refine Prod.ext rfl ?_
    have : (2 * R + d) • u = y - x := by rw [hu, smul_smul, mul_inv_cancel₀ hRd.ne', one_smul]
    simp only
    have e : (d + R) • u + (x + R • u) = x + (2 * R + d) • u := by module
    rw [e, this]; abel

lemma motionInv_doubleCone (L : E3 ≃ₗᵢ[ℝ] E3) (a c : Spacetime) (R : ℝ) :
    motionInv L a ⁻¹' doubleCone c R = doubleCone (motion L a c) R := by
  ext x
  simp only [Set.mem_preimage, doubleCone, Set.mem_ofPred_eq, motionInv, motion]
  have h1 : x.1 - a.1 - c.1 = x.1 - (c.1 + a.1) := by ring
  have h2 : ‖L.symm (x.2 - a.2) - c.2‖ = ‖x.2 - (L c.2 + a.2)‖ := by
    rw [← L.norm_map, map_sub, L.apply_symm_apply]; congr 1; abel
  rw [h1, h2]

lemma doubleCone_left (R : ℝ) : doubleCone (0, (-R) • e₁) R ⊆ leftWedge := fun x hx => by
  simp only [doubleCone, Set.mem_ofPred_eq, sub_zero] at hx
  have := (le_abs_self _).trans (abs_coord_le (x.2 - (-R) • e₁))
  simp only [PiLp.sub_apply, PiLp.smul_apply, e₁_zero, smul_eq_mul, mul_one] at this
  change x.2 0 < -|x.1|
  linarith

lemma doubleCone_right (R d : ℝ) : doubleCone (0, (d + R) • e₁) R ⊆ rightWedge d := fun x hx => by
  simp only [doubleCone, Set.mem_ofPred_eq, sub_zero] at hx
  have := (neg_le_abs _).trans (abs_coord_le (x.2 - (d + R) • e₁))
  simp only [PiLp.sub_apply, PiLp.smul_apply, e₁_zero, smul_eq_mul, mul_one] at this
  change d + |x.1| < x.2 0
  linarith

/-- Two double cones of radius `R` at equal times, at distance `d` from each other. -/
lemma wedgeSeparated_doubleCones {R d : ℝ} (hRd : 0 < 2 * R + d) {x y : E3}
    (h : dist x y = 2 * R + d) (t : ℝ) :
    WedgeSeparated d (doubleCone (t, x) R) (doubleCone (t, y) R) := by
  obtain ⟨L, a, h1, h2⟩ := exists_motion hRd h t
  refine ⟨L, a, ?_, ?_⟩
  · rw [← h1, ← motionInv_doubleCone]; exact Set.preimage_mono (doubleCone_left R)
  · rw [← h2, ← motionInv_doubleCone]; exact Set.preimage_mono (doubleCone_right R d)

/-! ### Compact subsets of a wedge lie in large double cones -/

lemma isOpen_doubleCone (c : Spacetime) (R : ℝ) : IsOpen (doubleCone c R) :=
  isOpen_lt (((continuous_fst.sub continuous_const).abs).add
    (continuous_snd.sub continuous_const).norm) continuous_const

lemma doubleCone_mono {c c' : Spacetime} {R R' : ℝ} (h : |c.1 - c'.1| + ‖c.2 - c'.2‖ ≤ R' - R) :
    doubleCone c R ⊆ doubleCone c' R' := fun x hx => by
  simp only [doubleCone, Set.mem_ofPred_eq] at hx ⊢
  have h1 := abs_sub_le x.1 c.1 c'.1
  have h2 := norm_sub_le_norm_sub_add_norm_sub x.2 c.2 c'.2
  linarith

lemma norm_smul_e₁ (r : ℝ) : ‖r • e₁‖ = |r| := by simp [norm_smul, e₁]

/-- A compact set in the wedge `|x⁰| < s (x¹ - e)`, `s = ±1`, lies in all large double cones that
touch the edge. -/
lemma compact_subset_doubleCone {s e : ℝ} (hs : s = 1 ∨ s = -1) {K : Set Spacetime}
    (hK : IsCompact K) (h : ∀ x ∈ K, |x.1| < s * (x.2 0 - e)) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R, R₀ ≤ R → K ⊆ doubleCone (0, (e + s * R) • e₁) R := by
  have hs1 : |s| = 1 := by rcases hs with h | h <;> simp [h]
  have hs2 : s * s = 1 := by rcases hs with h | h <;> simp [h]
  have mono : ∀ R R', R ≤ R' →
      doubleCone (0, (e + s * R) • e₁) R ⊆ doubleCone (0, (e + s * R') • e₁) R' := fun R R' hR => by
    refine doubleCone_mono ?_
    simp only [sub_self, abs_zero, zero_add]
    rw [← sub_smul, norm_smul_e₁]
    have : e + s * R - (e + s * R') = s * (R - R') := by ring
    rw [this, abs_mul, hs1, one_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hR)]
  have cover : K ⊆ ⋃ R : ℝ, doubleCone (0, (e + s * R) • e₁) R := fun x hx => by
    have hx' := h x hx
    set w := s * (x.2 0 - e) with hw
    set N := ‖x.2 - e • e₁‖ with hN
    have hgap : 0 < w - |x.1| := by linarith
    set R := |x.1| + N ^ 2 / (2 * (w - |x.1|)) + 1 with hR
    have hq : 0 ≤ N ^ 2 / (2 * (w - |x.1|)) := by positivity
    have hR1 : |x.1| < R := by linarith
    refine Set.mem_iUnion.mpr ⟨R, ?_⟩
    simp only [doubleCone, Set.mem_ofPred_eq, sub_zero]
    have hsq : ‖x.2 - (e + s * R) • e₁‖ ^ 2 = N ^ 2 - 2 * R * w + R ^ 2 := by
      have e1 : x.2 - (e + s * R) • e₁ = (x.2 - e • e₁) - (s * R) • e₁ := by module
      have e2 : ⟪x.2 - e • e₁, (s * R) • e₁⟫_ℝ = R * w := by
        rw [inner_smul_right, inner_e₁]
        simp only [PiLp.sub_apply, PiLp.smul_apply, e₁_zero, smul_eq_mul, mul_one, hw]
        ring
      rw [e1, norm_sub_sq_real, e2, norm_smul_e₁, sq_abs]
      linear_combination R ^ 2 * hs2
    have h3 : N ^ 2 < 2 * R * (w - |x.1|) := by
      have h4 : N ^ 2 / (2 * (w - |x.1|)) < R := by linarith [abs_nonneg x.1]
      rw [div_lt_iff₀ (by positivity)] at h4; linarith
    have h5 : ‖x.2 - (e + s * R) • e₁‖ < R - |x.1| := by
      refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
      rw [hsq]; nlinarith [sq_nonneg |x.1|]
    linarith
  obtain ⟨R₁, hR₁⟩ := hK.elim_directed_cover _ (fun R => isOpen_doubleCone _ _) cover
    (fun R R' => ⟨max R R', mono _ _ (le_max_left _ _), mono _ _ (le_max_right _ _)⟩)
  exact ⟨max R₁ 1, by positivity, fun R hR => hR₁.trans (mono _ _ ((le_max_left _ _).trans hR))⟩

/-! ### The algebras of wedge-separated regions commute -/

/-- The test function `x ↦ F (motion L a x)`. -/
noncomputable def pull (L : E3 ≃ₗᵢ[ℝ] E3) (a : Spacetime) (F : RealTestFunction) :
    RealTestFunction := mv L.symm (-a.1, -L.symm a.2) F

lemma pull_val (L : E3 ≃ₗᵢ[ℝ] E3) (a x : Spacetime) :
    motionInv L.symm (-a.1, -L.symm a.2) x = motion L a x := by
  simp [motionInv, motion]

lemma tsupport_pull {L : E3 ≃ₗᵢ[ℝ] E3} {a : Spacetime} {F : RealTestFunction} {O W : Set Spacetime}
    (hF : tsupport F.1 ⊆ O) (hO : O ⊆ motionInv L a ⁻¹' W) : tsupport (pull L a F).1 ⊆ W :=
  fun x hx => by
    have h1 := hO (hF (tsupport_mv _ _ _ hx))
    rw [Set.mem_preimage, pull_val, motionInv_motion] at h1
    exact h1

/-- Test functions with wedge-separated supports have a real one-particle inner product. -/
theorem inner_symm_of_separated {m : ℝ} (hm : 0 < m) {d : ℝ} (hd : 0 ≤ d) {O₁ O₂ : Set Spacetime}
    (h : WedgeSeparated d O₁ O₂) (F G : RealTestFunction) (hF : tsupport F.1 ⊆ O₁)
    (hG : tsupport G.1 ⊆ O₂) : oneParticleInner m F G = oneParticleInner m G F := by
  obtain ⟨L, a, h1, h2⟩ := h
  have := oneParticleInner_local hm hd (pull L a F) (pull L a G) (tsupport_pull hF h1)
    (tsupport_pull hG h2)
  rwa [pull, pull, oneParticleInner_mv, oneParticleInner_mv] at this

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma commute_star_of_unitary {A S : H →L[ℂ] H} (hS : S ∈ unitary (H →L[ℂ] H)) (h : Commute S A) :
    Commute (star S) A := by
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.mp hS
  calc star S * A = star S * A * (S * star S) := by rw [h2, mul_one]
    _ = star S * (S * A) * star S := by rw [h.eq]; simp only [mul_assoc]
    _ = A * star S := by rw [← mul_assoc, h1, one_mul]

/-- An operator that commutes with a set of unitaries commutes with the algebra it generates. -/
lemma commute_generated {S : Set (H →L[ℂ] H)} (hS : ∀ s ∈ S, s ∈ unitary (H →L[ℂ] H))
    {A B : H →L[ℂ] H} (hA : ∀ s ∈ S, Commute s A) (hB : B ∈ generatedVNA S) : Commute A B := by
  rw [generatedVNA, VonNeumannAlgebra.mem_commutant_iff] at hB
  refine hB A ?_
  change A ∈ StarSubalgebra.centralizer ℂ S
  rw [StarSubalgebra.mem_centralizer_iff]
  exact fun s hs => ⟨hA s hs, commute_star_of_unitary (hS s hs) (hA s hs)⟩

lemma weyl_commute {m : ℝ} (V : FreeFieldVacuum m H) {F G : RealTestFunction} (hm : 0 < m)
    (h : oneParticleInner m F G = oneParticleInner m G F) : Commute (V.weyl F) (V.weyl G) := by
  have h0 : (oneParticleInner m F G).im = 0 := by
    obtain ⟨K, _, _, κ, _, _, hκ⟩ := oneParticle_map hm
    rw [← hκ, ← hκ] at h
    have h1 := congrArg im (inner_conj_symm (𝕜 := ℂ) (κ F) (κ G))
    rw [conj_im, ← h] at h1
    rw [← hκ]; linarith
  have hc : F + G = G + F := Subtype.ext (add_comm F.1 G.1)
  change _ * _ = _ * _
  rw [V.weyl_mul, V.weyl_mul, ← h, h0, hc]

/-- **Locality.** The algebras of wedge-separated regions commute. -/
theorem localAlgebra_commute {m : ℝ} (hm : 0 < m) (V : FreeFieldVacuum m H) {d : ℝ} (hd : 0 ≤ d)
    {O₁ O₂ : Set Spacetime} (h : WedgeSeparated d O₁ O₂) {A B : H →L[ℂ] H}
    (hA : A ∈ localAlgebra V O₁) (hB : B ∈ localAlgebra V O₂) : Commute A B := by
  refine commute_generated (fun s hs => ?_) (fun s hs => ?_) hB
  · obtain ⟨G, -, rfl⟩ := hs; exact V.weyl_mem_unitary G
  · obtain ⟨G, hG, rfl⟩ := hs
    refine commute_generated (fun s hs => ?_) (fun s hs => ?_) hA
    · obtain ⟨F, -, rfl⟩ := hs; exact V.weyl_mem_unitary F
    · obtain ⟨F, hF, rfl⟩ := hs
      exact weyl_commute V hm (inner_symm_of_separated hm hd h F G hF hG)

end N16
