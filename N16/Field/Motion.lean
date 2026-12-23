import N16.Field.OneParticle

/-!
# Euclidean motions and time translations of test functions

They preserve the one-particle inner product.

Paper: Section 6.
-/

open scoped ComplexConjugate InnerProductSpace ContDiff
open VacuumBellSeparation Complex MeasureTheory

namespace N16

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The inverse of the motion `(x⁰, 𝐱) ↦ (x⁰ + a⁰, L 𝐱 + 𝐚)`. -/
noncomputable def motionInv (L : E3 ≃ₗᵢ[ℝ] E3) (a : Spacetime) (x : Spacetime) : Spacetime :=
  (x.1 - a.1, L.symm (x.2 - a.2))

/-- The motion `(x⁰, 𝐱) ↦ (x⁰ + a⁰, L 𝐱 + 𝐚)`. -/
noncomputable def motion (L : E3 ≃ₗᵢ[ℝ] E3) (a : Spacetime) (x : Spacetime) : Spacetime :=
  (x.1 + a.1, L x.2 + a.2)

lemma motionInv_motion (L : E3 ≃ₗᵢ[ℝ] E3) (a x : Spacetime) : motionInv L a (motion L a x) = x := by
  simp [motionInv, motion]

lemma motion_motionInv (L : E3 ≃ₗᵢ[ℝ] E3) (a x : Spacetime) : motion L a (motionInv L a x) = x := by
  simp [motionInv, motion]

lemma contDiff_motionInv (L : E3 ≃ₗᵢ[ℝ] E3) (a : Spacetime) : ContDiff ℝ ∞ (motionInv L a) :=
  (contDiff_fst.sub contDiff_const).prodMk (L.symm.contDiff.comp (contDiff_snd.sub contDiff_const))

lemma continuous_motion (L : E3 ≃ₗᵢ[ℝ] E3) (a : Spacetime) : Continuous (motion L a) :=
  (continuous_fst.add continuous_const).prodMk
    ((L.continuous.comp continuous_snd).add continuous_const)

/-- The motion as a homeomorphism. -/
noncomputable def motionHomeo (L : E3 ≃ₗᵢ[ℝ] E3) (a : Spacetime) : Spacetime ≃ₜ Spacetime where
  toFun := motionInv L a
  invFun := motion L a
  left_inv := motion_motionInv L a
  right_inv := motionInv_motion L a
  continuous_toFun := (contDiff_motionInv L a).continuous
  continuous_invFun := continuous_motion L a

/-- The moved test function. -/
noncomputable def mv (L : E3 ≃ₗᵢ[ℝ] E3) (a : Spacetime) (F : RealTestFunction) : RealTestFunction :=
  ⟨fun x => F.1 (motionInv L a x), F.2.1.comp (contDiff_motionInv L a),
    F.2.2.comp_homeomorph (motionHomeo L a)⟩

lemma tsupport_mv (L : E3 ≃ₗᵢ[ℝ] E3) (a : Spacetime) (F : RealTestFunction) :
    tsupport (mv L a F).1 ⊆ motionInv L a ⁻¹' tsupport F.1 :=
  closure_minimal (fun _ hx => subset_tsupport F.1 hx)
    ((isClosed_tsupport _).preimage (contDiff_motionInv L a).continuous)

lemma measurePreserving_motion (L : E3 ≃ₗᵢ[ℝ] E3) (a : Spacetime) :
    MeasurePreserving (motion L a) := by
  have h1 : MeasurePreserving (fun t : ℝ => t + a.1) := measurePreserving_add_right volume a.1
  have h2 : MeasurePreserving (fun x : E3 => L x + a.2) :=
    (measurePreserving_add_right volume a.2).comp L.measurePreserving
  exact h1.prod h2

lemma dispersion_isom (m : ℝ) (L : E3 ≃ₗᵢ[ℝ] E3) (p : E3) : dispersion m (L p) = dispersion m p :=
    by
  simp [dispersion]

/-- The one-particle function of a moved test function. -/
lemma oneParticle_mv (m : ℝ) (L : E3 ≃ₗᵢ[ℝ] E3) (a : Spacetime) (F : RealTestFunction) (p : E3) :
    oneParticle m (mv L a F) (L p)
      = cexp (I * ((dispersion m p * a.1 - ⟪L p, a.2⟫_ℝ : ℝ) : ℂ)) * oneParticle m F p := by
  unfold oneParticle
  have hme : MeasurableEmbedding (motion L a) := (motionHomeo L a).symm.measurableEmbedding
  rw [← (measurePreserving_motion L a).integral_comp hme, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have e : (mv L a F).1 (motion L a x) = F.1 x := by
    change F.1 (motionInv L a (motion L a x)) = _; rw [motionInv_motion]
  simp only [e]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [motion, dispersion_isom, inner_add_right, LinearIsometryEquiv.inner_map_map]
  push_cast; ring

lemma oneParticleInner_mv (m : ℝ) (L : E3 ≃ₗᵢ[ℝ] E3) (a : Spacetime) (F G : RealTestFunction) :
    oneParticleInner m (mv L a F) (mv L a G) = oneParticleInner m F G := by
  unfold oneParticleInner
  rw [← L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [oneParticle_mv, dispersion_isom, map_mul]
  set z := cexp (I * ((dispersion m p * a.1 - ⟪L p, a.2⟫_ℝ : ℝ) : ℂ)) with hz
  have : conj z * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz, mul_comm I,
      Complex.norm_exp_ofReal_mul_I]; simp
  linear_combination (conj (oneParticle m F p) * oneParticle m G p
    * ((1 / (2 * (2 * Real.pi) ^ 3 * dispersion m p) : ℝ) : ℂ)) * this

/-- The moved complex test function. -/
noncomputable def CTest.mv (L : E3 ≃ₗᵢ[ℝ] E3) (a : Spacetime) (F : CTest) : CTest :=
    (N16.mv L a F.1, N16.mv L a F.2)

lemma CTest.mv_bar (L : E3 ≃ₗᵢ[ℝ] E3) (a : Spacetime) (F : CTest) : (F.mv L a).bar = F.bar.mv L a :=
  rfl

lemma ctInner_mv (m : ℝ) (L : E3 ≃ₗᵢ[ℝ] E3) (a : Spacetime) (F G : CTest) :
    ctInner m (F.mv L a) (G.mv L a) = ctInner m F G := by
  simp only [ctInner, CTest.mv, oneParticleInner_mv]

end N16
