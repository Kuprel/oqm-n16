import N16.Violation.PacketIdentities
import N16.Field.OneParticle

/-!
# Locality of the one-particle inner product

For real test functions supported in opposite wedges, `⟨κF, κG⟩ = ⟨κG, κF⟩`. In the rapidity
variable the two sides are the values of one holomorphic function on the lines `Im θ = 0` and
`Im θ = π`.

Paper: Section 7.
-/

open scoped ComplexConjugate ContDiff InnerProductSpace
open VacuumBellSeparation Complex MeasureTheory Filter Topology

namespace N16

namespace Loc

/-- An integral depending holomorphically on a parameter, with a compactly supported weight. -/
lemma differentiable_weighted {g : Spacetime → ℂ} (hg : Continuous g) (hg' : HasCompactSupport g)
    {F F' : ℂ → Spacetime → ℂ} (hF : Continuous (Function.uncurry F))
    (hF' : Continuous (Function.uncurry F')) (hd : ∀ z s, HasDerivAt (F · s) (F' z s) z) :
    Differentiable ℂ fun z => ∫ s : Spacetime, g s * F z s := by
  intro z₀
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z₀ 1).prod hg'.isCompact).exists_bound_of_continuousOn
    hF'.continuousOn
  have cF : ∀ z, Continuous (F z) := fun z => hF.comp (Continuous.prodMk_right z)
  have cF' : ∀ z, Continuous (F' z) := fun z => hF'.comp (Continuous.prodMk_right z)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (F := fun z s => g s * F z s) (F' := fun z s => g s * F' z s)
    (bound := fun s => ‖g s‖ * C) (Metric.closedBall_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => (hg.mul (cF z)).aestronglyMeasurable)
    ((hg.mul (cF z₀)).integrable_of_hasCompactSupport hg'.mul_right)
    (hg.mul (cF' z₀)).aestronglyMeasurable (ae_of_all _ fun s z hz => ?_)
    ((hg.integrable_of_hasCompactSupport hg').norm.mul_const C)
    (ae_of_all _ fun s z _ => (hd z s).const_mul (g s))).2.differentiableAt
  rw [norm_mul]
  by_cases hs : s ∈ tsupport g
  · exact mul_le_mul_of_nonneg_left (hC (z, s) ⟨hz, hs⟩) (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hs]

lemma norm_integral_exp_le {F : Spacetime → ℝ} (hF : Continuous F) (hF' : HasCompactSupport F)
    {g : Spacetime → ℂ} (hg : ∀ x ∈ tsupport F, (g x).re ≤ 0) :
    ‖∫ x, (F x : ℂ) * cexp (g x)‖ ≤ ∫ x, ‖F x‖ := by
  refine norm_integral_le_of_norm_le (hF.integrable_of_hasCompactSupport hF').norm
    (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ tsupport F
  · rw [norm_mul, norm_real, Complex.norm_exp]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (hg x hx))
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- The derivative of a function in a fixed direction. -/
noncomputable def dir (v : Spacetime) (F : Spacetime → ℝ) (x : Spacetime) : ℝ := fderiv ℝ F x v

lemma contDiff_dir (v : Spacetime) {F : Spacetime → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (dir v F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma hasCompactSupport_dir (v : Spacetime) {F : Spacetime → ℝ} (hF : HasCompactSupport F) :
    HasCompactSupport (dir v F) := hF.fderiv_apply ℝ v

lemma tsupport_dir (v : Spacetime) (F : Spacetime → ℝ) : tsupport (dir v F) ⊆ tsupport F :=
  tsupport_fderiv_apply_subset ℝ v

lemma ofReal_comp_support {F : Spacetime → ℝ} (hF : HasCompactSupport F) :
    HasCompactSupport fun x => (F x : ℂ) :=
  hF.comp_left (g := fun x : ℝ => (x : ℂ)) ofReal_zero

/-- Integration by parts against the exponential of a linear form. -/
lemma integral_dir_exp {F : Spacetime → ℝ} (hF : ContDiff ℝ ∞ F) (hF' : HasCompactSupport F)
    (L : Spacetime →L[ℝ] ℂ) (v : Spacetime) :
    ∫ x, (dir v F x : ℂ) * cexp (L x) = -(L v) * ∫ x, (F x : ℂ) * cexp (L x) := by
  have c1 : Continuous fun x => (F x : ℂ) := continuous_ofReal.comp hF.continuous
  have c2 : Continuous fun x => (dir v F x : ℂ) :=
    continuous_ofReal.comp (contDiff_dir v hF).continuous
  have c3 : Continuous fun x => cexp (L x) := by fun_prop
  have h1 : ∀ x, HasLineDerivAt ℝ (fun x => (F x : ℂ)) (dir v F x : ℂ) x v := fun x =>
    (ofRealCLM.hasFDerivAt.comp x
      ((hF.differentiable (by simp)) x).hasFDerivAt).hasLineDerivAt v
  have h2 : ∀ x, HasLineDerivAt ℝ (fun x => cexp (L x)) (cexp (L x) * L v) x v := fun x =>
    (L.hasFDerivAt (x := x)).cexp.hasLineDerivAt v
  have : (volume : Measure Spacetime).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod
      (volume : Measure (EuclideanSpace ℝ (Fin 3)))).IsAddHaarMeasure
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (B := ContinuousLinearMap.mul ℝ ℂ) (v := v)
    (f := fun x => (F x : ℂ)) (f' := fun x => (dir v F x : ℂ))
    (g := fun x => cexp (L x)) (g' := fun x => cexp (L x) * L v)
    ((c2.mul c3).integrable_of_hasCompactSupport
      (ofReal_comp_support (hasCompactSupport_dir v hF')).mul_right)
    ((c1.mul (c3.mul continuous_const)).integrable_of_hasCompactSupport
      (ofReal_comp_support hF').mul_right)
    ((c1.mul c3).integrable_of_hasCompactSupport (ofReal_comp_support hF').mul_right)
    (fun x _ => h1 x) (fun x _ => h2 x)
  simp only [ContinuousLinearMap.mul_apply'] at h
  rw [neg_mul, ← integral_const_mul, ← neg_eq_iff_eq_neg.mpr h, neg_inj]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

/-- Quadratic decay of Laplace type integrals, uniformly in the linear form. -/
lemma exists_exp_decay {F : Spacetime → ℝ} (hF : ContDiff ℝ ∞ F) (hF' : HasCompactSupport F)
    (v : Spacetime) : ∃ C, 0 ≤ C ∧ ∀ L : Spacetime →L[ℝ] ℂ, (∀ x ∈ tsupport F, (L x).re ≤ 0) →
      ‖∫ x, (F x : ℂ) * cexp (L x)‖ * (1 + ‖L v‖ ^ 2) ≤ C := by
  have d1 := contDiff_dir v hF
  have s1 := hasCompactSupport_dir v hF'
  refine ⟨(∫ x, ‖F x‖) + ∫ x, ‖dir v (dir v F) x‖, by positivity, fun L hL => ?_⟩
  have h1 := norm_integral_exp_le hF.continuous hF' hL
  have h2 := norm_integral_exp_le (contDiff_dir v d1).continuous (hasCompactSupport_dir v s1)
    (g := L) fun x hx => hL x (tsupport_dir v _ (tsupport_dir v _ hx))
  rw [integral_dir_exp d1 s1, integral_dir_exp hF hF'] at h2
  simp only [norm_mul, norm_neg] at h2
  nlinarith

/-- The phase of the one-particle function at complex rapidity, as a linear form. -/
noncomputable def ell (σ μ : ℝ) (k : ℝ × ℝ) (z : ℂ) : Spacetime →L[ℝ] ℂ :=
  (σ * I * (μ * Complex.cosh z)) • ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ _)
  + (σ * I * (μ * Complex.sinh z)) • ofRealCLM.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℝ ℝ _))
  + (-(σ * I * k.1)) • ofRealCLM.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (ContinuousLinearMap.snd ℝ ℝ _))
  + (-(σ * I * k.2)) • ofRealCLM.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (ContinuousLinearMap.snd ℝ ℝ _))

lemma ell_apply (σ μ : ℝ) (k : ℝ × ℝ) (z : ℂ) (x : Spacetime) : ell σ μ k z x =
    σ * I * (μ * (Complex.cosh z * x.1 + Complex.sinh z * x.2 0)
      - (k.1 * x.2 1 + k.2 * x.2 2)) := by
  have hp : ∀ (i : Fin 3) (y : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.proj (𝕜 := ℝ) i y = y i :=
    fun _ _ => rfl
  simp only [ell, add_apply, smul_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hp, smul_eq_mul]
  ring

/-- The one-particle function (`σ = 1`) or its conjugate (`σ = -1`) at complex rapidity. -/
noncomputable def hwave (F : Spacetime → ℝ) (σ μ : ℝ) (k : ℝ × ℝ) (z : ℂ) : ℂ :=
  ∫ x, (F x : ℂ) * cexp (ell σ μ k z x)

lemma cosh_strip (u l : ℝ) : Complex.cosh (u + l * I) =
    ((Real.cosh u * Real.cos l : ℝ) : ℂ) + ((Real.sinh u * Real.sin l : ℝ) : ℂ) * I := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  push_cast; ring

/-- The first spatial direction. -/
noncomputable def e1 : Spacetime := (0, EuclideanSpace.single 0 1)

lemma ell_e1 (σ μ : ℝ) (k : ℝ × ℝ) (z : ℂ) : ell σ μ k z e1 = σ * I * (μ * Complex.sinh z) := by
  rw [ell_apply]; simp [e1]

lemma re_ell_nonpos {σ μ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hμ : 0 < μ) (k : ℝ × ℝ) (θ : ℝ) {l : ℝ}
    (h0 : 0 ≤ l) (h1 : l ≤ Real.pi) {x : Spacetime} (hx : |x.1| < σ * x.2 0) :
    (ell σ μ k (θ + l * I) x).re ≤ 0 := by
  have e : (ell σ μ k (θ + l * I) x).re
      = -(μ * Real.sin l * (Real.sinh θ * (σ * x.1) + Real.cosh θ * (σ * x.2 0))) := by
    rw [ell_apply, Exact.sinh_strip, cosh_strip]
    simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
  have h2 : |σ * x.1| = |x.1| := by rcases hσ with rfl | rfl <;> simp
  have h3 : |Real.sinh θ| ≤ Real.cosh θ := by
    rw [Real.abs_sinh, ← Real.cosh_abs]; exact (Real.sinh_lt_cosh _).le
  have h4 : -(|Real.sinh θ| * |σ * x.1|) ≤ Real.sinh θ * (σ * x.1) := by
    rw [← abs_mul]; exact neg_abs_le _
  have h5 : |Real.sinh θ| * |σ * x.1| ≤ Real.cosh θ * (σ * x.2 0) := by
    rw [h2]; exact mul_le_mul h3 hx.le (abs_nonneg _) (Real.cosh_pos _).le
  rw [e]
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hμ.le hs) (by linarith))

lemma differentiable_hwave {F : Spacetime → ℝ} (hF : Continuous F) (hF' : HasCompactSupport F)
    (σ μ : ℝ) (k : ℝ × ℝ) : Differentiable ℂ (hwave F σ μ k) := by
  unfold hwave
  simp only [ell_apply]
  refine differentiable_weighted (g := fun x => (F x : ℂ)) (continuous_ofReal.comp hF)
    (ofReal_comp_support hF')
    (F := fun z x => cexp (σ * I * (μ * (Complex.cosh z * x.1 + Complex.sinh z * x.2 0)
      - (k.1 * x.2 1 + k.2 * x.2 2))))
    (F' := fun z x => cexp (σ * I * (μ * (Complex.cosh z * x.1 + Complex.sinh z * x.2 0)
      - (k.1 * x.2 1 + k.2 * x.2 2))) *
        (σ * I * (μ * (Complex.sinh z * x.1 + Complex.cosh z * x.2 0))))
    (by fun_prop) (by fun_prop) fun z x => ?_
  exact ((((((hasDerivAt_cosh z).mul_const (x.1 : ℂ)).add
    ((hasDerivAt_sinh z).mul_const (x.2 0 : ℂ))).const_mul (μ : ℂ)).sub_const _).const_mul
      ((σ : ℂ) * I)).cexp

/-- Quadratic decay in the rapidity, uniformly on the strip. -/
lemma exists_hwave_decay {F : Spacetime → ℝ} (hF : ContDiff ℝ ∞ F) (hF' : HasCompactSupport F)
    {σ μ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hμ : 0 < μ) (hs : ∀ x ∈ tsupport F, |x.1| < σ * x.2 0)
    (k : ℝ × ℝ) : ∃ C, 0 ≤ C ∧ ∀ θ l : ℝ, 0 ≤ l → l ≤ Real.pi →
      ‖hwave F σ μ k (θ + l * I)‖ ≤ C * (1 + θ ^ 2)⁻¹ := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_exp_decay hF hF' e1
  refine ⟨(1 + 1 / μ ^ 2) * C₀, by positivity, fun θ l h0 h1 => ?_⟩
  have h := hC (ell σ μ k (θ + l * I)) fun x hx => re_ell_nonpos hσ hμ k θ h0 h1 (hs x hx)
  change ‖hwave F σ μ k (θ + l * I)‖ * _ ≤ _ at h
  have n1 : ‖(σ : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have n2 : ‖ell σ μ k (θ + l * I) e1‖ ^ 2 = μ ^ 2 * ‖Complex.sinh (θ + l * I)‖ ^ 2 := by
    rw [ell_e1]
    simp only [norm_mul, n1, norm_I, one_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have a1 : 1 + θ ^ 2 ≤ (1 + 1 / μ ^ 2) * (1 + ‖ell σ μ k (θ + l * I) e1‖ ^ 2) := by
    have e : (1 + 1 / μ ^ 2) * (1 + μ ^ 2 * θ ^ 2)
        = 1 + θ ^ 2 + (1 / μ ^ 2 + μ ^ 2 * θ ^ 2) := by field_simp; ring
    have e' : 0 ≤ 1 / μ ^ 2 + μ ^ 2 * θ ^ 2 := by positivity
    have e'' := Exact.sq_le_norm_sinh θ l
    rw [n2]
    calc 1 + θ ^ 2 ≤ (1 + 1 / μ ^ 2) * (1 + μ ^ 2 * θ ^ 2) := by linarith
      _ ≤ _ := by gcongr
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc _ ≤ ‖hwave F σ μ k (θ + l * I)‖ *
        ((1 + 1 / μ ^ 2) * (1 + ‖ell σ μ k (θ + l * I) e1‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left a1 (norm_nonneg _)
    _ = (1 + 1 / μ ^ 2) * (‖hwave F σ μ k (θ + l * I)‖ *
        (1 + ‖ell σ μ k (θ + l * I) e1‖ ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

lemma conj_hwave (F : Spacetime → ℝ) (σ μ : ℝ) (k : ℝ × ℝ) (θ : ℝ) :
    conj (hwave F σ μ k θ) = hwave F (-σ) μ k θ := by
  unfold hwave
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [map_mul, ← Complex.exp_conj, ell_apply, conj_ofReal, conj_I, map_sub, map_add,
    ← Complex.cosh_conj, ← Complex.sinh_conj]
  push_cast; ring_nf

lemma hwave_shift (F : Spacetime → ℝ) (σ μ : ℝ) (k : ℝ × ℝ) (θ : ℝ) :
    hwave F σ μ k (θ + Real.pi * I) = hwave F (-σ) μ (-k) θ := by
  unfold hwave
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ell_apply, Complex.sinh_add_pi_mul_I, Complex.cosh_add_pi_mul_I, Prod.fst_neg,
    Prod.snd_neg]
  push_cast; ring_nf

/-- The contour shift for a product of a left and a right one-particle function. -/
lemma hwave_mul_shift (F G : RealTestFunction) (hF : ∀ x ∈ tsupport F.1, |x.1| < -1 * x.2 0)
    (hG : ∀ x ∈ tsupport G.1, |x.1| < 1 * x.2 0) {μ : ℝ} (hμ : 0 < μ) (k : ℝ × ℝ) :
    ∫ θ : ℝ, hwave F.1 (-1) μ k θ * hwave G.1 1 μ k θ
      = ∫ θ : ℝ, hwave F.1 1 μ (-k) θ * hwave G.1 (-1) μ (-k) θ := by
  obtain ⟨C, hC, h⟩ := exists_hwave_decay F.2.1 F.2.2 (Or.inr rfl) hμ hF k
  obtain ⟨C', hC', h'⟩ := exists_hwave_decay G.2.1 G.2.2 (Or.inl rfl) hμ hG k
  have key := Exact.contour_shift (f := fun z => hwave F.1 (-1) μ k z * hwave G.1 1 μ k z)
    ((differentiable_hwave F.2.1.continuous F.2.2 _ _ _).mul
      (differentiable_hwave G.2.1.continuous G.2.2 _ _ _)) (C := C * C') fun x l h0 h1 => by
    have e2 : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
    have e3 : ‖hwave G.1 1 μ k (x + l * I)‖ ≤ C' :=
      (h' x l h0 h1).trans (mul_le_of_le_one_right hC' e2)
    rw [norm_mul]
    calc _ ≤ C * (1 + x ^ 2)⁻¹ * C' :=
          mul_le_mul (h x l h0 h1) e3 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  simpa only [hwave_shift, neg_neg] using key

/-- Splitting off the first coordinate of `ℝ³`. -/
def split3 : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

lemma split3_apply (x : EuclideanSpace ℝ (Fin 3)) : split3 x = (x 0, (x 1, x 2)) := rfl

lemma volume_preserving_split3 : MeasurePreserving split3 := by
  unfold split3
  refine MeasurePreserving.trans (MeasurePreserving.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)) ?_
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)

lemma mu_pos {m : ℝ} (hm : 0 < m) (k : ℝ × ℝ) : 0 < mu m k :=
  Real.sqrt_pos.mpr (by positivity)

/-- The energy in rapidity coordinates. -/
lemma dispersion_eq {m : ℝ} (hm : 0 < m) (p : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (h : p 0 = -(mu m (p 1, p 2) * Real.sinh θ)) :
    dispersion m p = mu m (p 1, p 2) * Real.cosh θ := by
  have hμ := mu_pos hm (p 1, p 2)
  have h2 : mu m (p 1, p 2) ^ 2 = m ^ 2 + (p 1 ^ 2 + p 2 ^ 2) := Real.sq_sqrt (by positivity)
  unfold dispersion
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, h]
  linear_combination -h2 - mu m (p 1, p 2) ^ 2 * Real.cosh_sq_sub_sinh_sq θ

/-- The substitution `t = -μ sinh θ` on the line. -/
lemma integral_sinh {μ : ℝ} (hμ : 0 < μ) (f : ℝ → ℂ) :
    ∫ t, f t = ∫ θ, ((μ * Real.cosh θ : ℝ) : ℂ) * f (-(μ * Real.sinh θ)) := by
  have h1 : ∀ θ ∈ (Set.univ : Set ℝ), HasDerivWithinAt (fun θ => -(μ * Real.sinh θ))
      (-(μ * Real.cosh θ)) Set.univ θ :=
    fun θ _ => ((Real.hasDerivAt_sinh θ).const_mul μ).neg.hasDerivWithinAt
  have h2 : Set.InjOn (fun θ => -(μ * Real.sinh θ)) Set.univ := fun a _ b _ hab =>
    Real.sinh_injective (mul_left_cancel₀ hμ.ne' (neg_injective hab))
  have h3 : (fun θ => -(μ * Real.sinh θ)) '' Set.univ = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ⟨Real.arsinh (-t / μ), Set.mem_univ _, ?_⟩
    simp only [Real.sinh_arsinh]
    field_simp
  have := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ h1 h2 f
  rw [h3, setIntegral_univ, setIntegral_univ] at this
  rw [this]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only
  rw [abs_neg, abs_of_pos (mul_pos hμ (Real.cosh_pos θ)), Complex.real_smul]

lemma oneParticle_eq_hwave {m : ℝ} (hm : 0 < m) (F : RealTestFunction)
    (p : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) (h : p 0 = -(mu m (p 1, p 2) * Real.sinh θ)) :
    oneParticle m F p = hwave F.1 1 (mu m (p 1, p 2)) (p 1, p 2) θ := by
  unfold oneParticle hwave
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hi : ⟪p, x.2⟫_ℝ = p 0 * x.2 0 + (p 1 * x.2 1 + p 2 * x.2 2) := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring
  simp only [ell_apply]
  rw [mul_comm, dispersion_eq hm p θ h, hi, h]
  push_cast; ring_nf

/-- The one-particle inner product in rapidity coordinates. -/
lemma oneParticleInner_eq {m : ℝ} (hm : 0 < m) (F G : RealTestFunction) :
    oneParticleInner m F G = ∫ k : ℝ × ℝ, ((1 / (2 * (2 * Real.pi) ^ 3) : ℝ) : ℂ) *
      ∫ θ : ℝ, conj (hwave F.1 1 (mu m k) k θ) * hwave G.1 1 (mu m k) k θ := by
  set Φ : EuclideanSpace ℝ (Fin 3) → ℂ := fun p => conj (oneParticle m F p) * oneParticle m G p *
    ((1 / (2 * (2 * Real.pi) ^ 3 * dispersion m p) : ℝ) : ℂ) with hΦ
  have he := volume_preserving_split3.symm split3
  have h1 : Integrable (fun q => Φ (split3.symm q)) :=
    (he.integrable_comp_emb split3.symm.measurableEmbedding).mpr (integrable_oneParticle_mul hm F G)
  change ∫ p, Φ p = _
  rw [← he.integral_comp' Φ]
  change ∫ q, Φ (split3.symm q) ∂(volume.prod volume) = _
  rw [integral_prod_symm _ h1]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only
  rw [integral_sinh (mu_pos hm k), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only
  set p : EuclideanSpace ℝ (Fin 3) := split3.symm (-(mu m k * Real.sinh θ), k) with hp
  have hp' : split3 p = (-(mu m k * Real.sinh θ), k) := split3.apply_symm_apply _
  rw [split3_apply] at hp'
  have hk : (p 1, p 2) = k := congrArg Prod.snd hp'
  have h0 : p 0 = -(mu m (p 1, p 2) * Real.sinh θ) := by rw [hk]; exact congrArg Prod.fst hp'
  rw [hΦ]
  simp only
  rw [oneParticle_eq_hwave hm F p θ h0, oneParticle_eq_hwave hm G p θ h0, dispersion_eq hm p θ h0,
    hk]
  have hw : (((mu m k * Real.cosh θ : ℝ) : ℂ)) *
      ((1 / (2 * (2 * Real.pi) ^ 3 * (mu m k * Real.cosh θ)) : ℝ) : ℂ) =
      ((1 / (2 * (2 * Real.pi) ^ 3) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    have h3 := (mu_pos hm k).ne'
    have h4 := (Real.cosh_pos θ).ne'
    field_simp
  linear_combination (conj (hwave F.1 1 (mu m k) k θ) * hwave G.1 1 (mu m k) k θ) * hw

end Loc

open Loc

/-- Locality: test functions supported in opposite wedges have a real one-particle inner product,
so their fields commute. -/
theorem oneParticleInner_local {m : ℝ} (hm : 0 < m) {d : ℝ} (hd : 0 ≤ d) (F G : RealTestFunction)
    (hF : tsupport F.1 ⊆ leftWedge) (hG : tsupport G.1 ⊆ rightWedge d) :
    oneParticleInner m F G = oneParticleInner m G F := by
  have hF' : ∀ x ∈ tsupport F.1, |x.1| < -1 * x.2 0 := fun x hx => by
    have : x.2 0 < -|x.1| := hF hx
    linarith
  have hG' : ∀ x ∈ tsupport G.1, |x.1| < 1 * x.2 0 := fun x hx => by
    have : d + |x.1| < x.2 0 := hG hx
    linarith
  rw [oneParticleInner_eq hm, oneParticleInner_eq hm,
    ← integral_neg_eq_self (fun k : ℝ × ℝ => ((1 / (2 * (2 * Real.pi) ^ 3) : ℝ) : ℂ) *
      ∫ θ : ℝ, conj (hwave G.1 1 (mu m k) k θ) * hwave F.1 1 (mu m k) k θ)]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  simp only [conj_hwave, Exact.mu_neg]
  rw [hwave_mul_shift F G hF' hG' (mu_pos hm k) k]
  simp only [mul_comm]

end N16
