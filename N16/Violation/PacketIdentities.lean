import N16.Violation.ThreePackets

/-!
# Exact identities for the packet inner products

The charge selection rule, the locality identity, and the contour shifts by `iπ` in the rapidity
variable.

Paper: Section 4.
-/

open scoped ComplexConjugate ContDiff
open VacuumBellSeparation Complex MeasureTheory Filter Topology

namespace N16

namespace Exact

/-- Rotation of the plane by a right angle. -/
def rot : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  MeasurableEquiv.prodComm.trans ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ))

lemma integral_rot (f : ℝ × ℝ → ℂ) : ∫ z : ℝ × ℝ, f (-z.2, z.1) = ∫ z, f z := by
  have h : MeasurePreserving rot volume volume := by
    have h1 : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
      Measure.measurePreserving_swap
    have h2 : MeasurePreserving (Prod.map (fun x : ℝ => -x) (id : ℝ → ℝ))
        (volume : Measure (ℝ × ℝ)) volume :=
      (Measure.measurePreserving_neg _).prod (MeasurePreserving.id _)
    exact h2.comp h1
  exact h.integral_comp' f

/-- The transverse transform of a conjugate function. -/
lemma conj_zhat (ζ : ℝ × ℝ → ℂ) (k : ℝ × ℝ) :
    conj (zhat (fun z => conj (ζ z)) k) = zhat ζ (-k) := by
  unfold zhat
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [map_mul, conj_conj, ← Complex.exp_conj, map_neg, conj_I, conj_ofReal, Prod.fst_neg,
    Prod.snd_neg]
  congr 2
  push_cast; ring

/-- `ẑeta0` has charge one under rotation by a right angle. -/
lemma zhat_zeta0_rot (k : ℝ × ℝ) : zhat zeta0 (-k.2, k.1) = I * zhat zeta0 k := by
  unfold zhat
  rw [← integral_rot, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [zeta0, beta0.neg]
  rw [show ((-k.2 * -z.2 + k.1 * z.1 : ℝ) : ℂ) = ((k.1 * z.1 + k.2 * z.2 : ℝ) : ℂ) by
    push_cast; ring]
  push_cast
  linear_combination (-(z.2 : ℂ) * (beta0 z.1 : ℂ) * (beta0 z.2 : ℂ) *
    cexp (-(I * (k.1 * z.1 + k.2 * z.2)))) * I_sq

lemma zhat_conj_zeta0_rot (k : ℝ × ℝ) :
    zhat (fun z => conj (zeta0 z)) (-k.2, k.1) = -I * zhat (fun z => conj (zeta0 z)) k := by
  have h : ∀ q, zhat (fun z => conj (zeta0 z)) q = conj (zhat zeta0 (-q)) := fun q => by
    rw [← conj_zhat, conj_conj]
  rw [h, h, show -((-k.2, k.1) : ℝ × ℝ) = (-(-k).2, (-k).1) by simp, zhat_zeta0_rot, map_mul,
    conj_I]

lemma mu_rot (m : ℝ) (k : ℝ × ℝ) : mu m (-k.2, k.1) = mu m k := by
  simp [mu, add_comm]

lemma amp_rot {m : ℝ} {P : Packet} {c : ℂ} (h : ∀ k : ℝ × ℝ, zhat P.ζ (-k.2, k.1) = c * zhat P.ζ k)
    (k : ℝ × ℝ) (θ : ℝ) : P.amp m (-k.2, k.1) θ = c * P.amp m k θ := by
  simp only [Packet.amp, h, mu_rot]; ring

lemma ampInner_eq_zero {m : ℝ} {P P' : Packet} {c c' : ℂ}
    (h : ∀ k : ℝ × ℝ, zhat P.ζ (-k.2, k.1) = c * zhat P.ζ k)
    (h' : ∀ k : ℝ × ℝ, zhat P'.ζ (-k.2, k.1) = c' * zhat P'.ζ k) (hc : conj c * c' = -1) :
    ampInner m P P' = 0 := by
  have key : ∫ k : ℝ × ℝ, ∫ θ : ℝ, conj (P.amp m k θ) * P'.amp m k θ
      = -∫ k : ℝ × ℝ, ∫ θ : ℝ, conj (P.amp m k θ) * P'.amp m k θ := by
    conv_lhs => rw [← integral_rot]
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp only [amp_rot h, amp_rot h', ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [map_mul]
    linear_combination (conj (P.amp m k θ) * P'.amp m k θ) * hc
  rw [ampInner, self_eq_neg.mp key, mul_zero]

/-- Contour shift by `iπ` for an entire function with quadratic decay on the strip. -/
lemma contour_shift {f : ℂ → ℂ} (hf : Differentiable ℂ f) {C : ℝ}
    (hC : ∀ x l : ℝ, 0 ≤ l → l ≤ Real.pi → ‖f (x + l * I)‖ ≤ C * (1 + x ^ 2)⁻¹) :
    ∫ x : ℝ, f x = ∫ x : ℝ, f (x + Real.pi * I) := by
  have hBi : Integrable fun x : ℝ => C * (1 + x ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul C
  have i0 : Integrable fun x : ℝ => f x :=
    hBi.mono' (hf.continuous.comp continuous_ofReal).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa using hC x 0 le_rfl Real.pi_pos.le)
  have i1 : Integrable fun x : ℝ => f (x + Real.pi * I) :=
    hBi.mono' (hf.continuous.comp (continuous_ofReal.add continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun x => hC x _ Real.pi_pos.le le_rfl)
  have t0 := intervalIntegral_tendsto_integral i0 tendsto_neg_atTop_atBot tendsto_id
  have t1 := intervalIntegral_tendsto_integral i1 tendsto_neg_atTop_atBot tendsto_id
  have hsq : Tendsto (fun R : ℝ => C * (1 + R ^ 2)⁻¹ * |Real.pi - 0|) atTop (𝓝 0) := by
    have : Tendsto (fun R : ℝ => 1 + R ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    simpa using (this.inv_tendsto_atTop.const_mul C).mul_const |Real.pi - 0|
  have side : ∀ e : ℝ → ℝ, (∀ R, (e R) ^ 2 = R ^ 2) →
      Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..Real.pi, f (e R + y * I)) atTop (𝓝 0) := by
    intro e he
    refine squeeze_zero_norm (fun R => ?_) hsq
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [Set.uIoc_of_le Real.pi_pos.le] at hy
    rw [← he R]
    exact hC _ _ hy.1.le hy.2
  have key : ∀ R : ℝ, (∫ x in (-R)..R, f x) - (∫ x in (-R)..R, f (x + Real.pi * I))
      = I * (∫ y in (0 : ℝ)..Real.pi, f ((-R : ℝ) + y * I))
        - I * (∫ y in (0 : ℝ)..Real.pi, f (R + y * I)) := by
    intro R
    have h := integral_boundary_rect_eq_zero_of_differentiableOn f ((-R : ℝ) : ℂ)
      ((R : ℂ) + Real.pi * I) hf.differentiableOn
    simp only [ofReal_re, ofReal_im, add_re, add_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one,
      zero_mul, sub_zero, add_zero, zero_add, ofReal_zero, smul_eq_mul] at h
    linear_combination h
  have lim := ((side (fun R => -R) (fun R => by ring)).const_mul I).sub
    ((side (fun R => R) (fun R => rfl)).const_mul I)
  rw [mul_zero, sub_zero] at lim
  refine sub_eq_zero.mp (tendsto_nhds_unique ((t0.sub t1).congr fun R => ?_) lim)
  exact key R

/-- An integral depending holomorphically on a parameter, with a compactly supported weight. -/
lemma differentiable_weighted {g : ℝ → ℂ} (hg : Continuous g) (hg' : HasCompactSupport g)
    {F F' : ℂ → ℝ → ℂ} (hF : Continuous (Function.uncurry F))
    (hF' : Continuous (Function.uncurry F')) (hd : ∀ z s, HasDerivAt (F · s) (F' z s) z) :
    Differentiable ℂ fun z => ∫ s : ℝ, g s * F z s := by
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

lemma differentiable_lap {η : ℝ → ℝ} (hη : Continuous η) (hη' : HasCompactSupport η) :
    Differentiable ℂ (lap η) := by
  unfold lap
  refine differentiable_weighted (g := fun y => (η y : ℂ)) (F := fun q y => cexp (I * q * y))
    (F' := fun q y => cexp (I * q * y) * (I * y)) (continuous_ofReal.comp hη)
    (hη'.comp_left (g := fun x : ℝ => (x : ℂ)) ofReal_zero) (by fun_prop) (by fun_prop)
    fun z s => ?_
  have h : HasDerivAt (fun q : ℂ => I * q * s) (I * s) z := by
    simpa using ((hasDerivAt_id z).const_mul I).mul_const (s : ℂ)
  exact h.cexp

/-- `lap η` is bounded on the closed upper half plane. -/
lemma norm_lap_le {η : ℝ → ℝ} (hη : Continuous η) (hη' : HasCompactSupport η)
    (hη0 : tsupport η ⊆ Set.Ioi 0) {q : ℂ} (hq : 0 ≤ q.im) : ‖lap η q‖ ≤ ∫ y, ‖η y‖ := by
  refine norm_integral_le_of_norm_le (hη.integrable_of_hasCompactSupport hη').norm
    (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ tsupport η
  · have h0 : 0 < y := hη0 hy
    rw [norm_mul, norm_real, Complex.norm_exp]
    refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
    simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    nlinarith [mul_nonneg hq h0.le]
  · simp [image_eq_zero_of_notMem_tsupport hy]

/-- Integration by parts against an exponential. -/
lemma integral_parts_exp {u u' : ℝ → ℂ} (hu : ∀ x, HasDerivAt u (u' x) x) (cu : Continuous u)
    (cu' : Continuous u') (su : HasCompactSupport u) (su' : HasCompactSupport u') (a : ℂ) :
    ∫ y : ℝ, u y * (cexp (a * y) * a) = -∫ y : ℝ, u' y * cexp (a * y) := by
  have hv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => cexp (a * y)) (cexp (a * x) * a) x := by
    intro x
    have h : HasDerivAt (fun y : ℝ => a * (y : ℂ)) a x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).const_mul a
    exact h.cexp
  have c3 : Continuous fun y : ℝ => cexp (a * y) := by fun_prop
  exact integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hu x) (fun x _ => hv x)
    ((cu.mul (c3.mul continuous_const)).integrable_of_hasCompactSupport su.mul_right)
    ((cu'.mul c3).integrable_of_hasCompactSupport su'.mul_right)
    ((cu.mul c3).integrable_of_hasCompactSupport su.mul_right)

lemma lap_deriv {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hη' : HasCompactSupport η) (q : ℂ) :
    lap (deriv η) q = -(I * q) * lap η q := by
  have cη' : Continuous (deriv η) := hη.continuous_deriv (by simp)
  have h := integral_parts_exp (u := fun y : ℝ => (η y : ℂ))
    (u' := fun y : ℝ => ((deriv η y : ℝ) : ℂ))
    (fun x => ((hη.differentiable (by simp)) x).hasDerivAt.ofReal_comp)
    (continuous_ofReal.comp hη.continuous) (continuous_ofReal.comp cη')
    (hη'.comp_left (g := fun x : ℝ => (x : ℂ)) ofReal_zero)
    (hη'.deriv.comp_left (g := fun x : ℝ => (x : ℂ)) ofReal_zero) (I * q)
  have h2 : ∫ y : ℝ, (η y : ℂ) * (cexp (I * q * y) * (I * q)) = I * q * lap η q := by
    unfold lap
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [h2] at h
  unfold lap at h ⊢
  rw [neg_mul, h, neg_neg]

/-- Quadratic decay of `lap η` on the closed upper half plane. -/
lemma exists_lap_decay {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hη' : HasCompactSupport η)
    (hη0 : tsupport η ⊆ Set.Ioi 0) :
    ∃ C, 0 ≤ C ∧ ∀ q : ℂ, 0 ≤ q.im → ‖lap η q‖ * (1 + ‖q‖ ^ 2) ≤ C := by
  have d1 : ContDiff ℝ ∞ (deriv η) := hη.deriv'
  have d2 : ContDiff ℝ ∞ (deriv (deriv η)) := d1.deriv'
  have s2 : tsupport (deriv (deriv η)) ⊆ Set.Ioi 0 :=
    (tsupport_deriv_subset.trans tsupport_deriv_subset).trans hη0
  refine ⟨(∫ y, ‖η y‖) + ∫ y, ‖deriv (deriv η) y‖, by positivity, fun q hq => ?_⟩
  have h1 := norm_lap_le hη.continuous hη' hη0 hq
  have h2 := norm_lap_le d2.continuous hη'.deriv.deriv s2 hq
  rw [lap_deriv d1 hη'.deriv, lap_deriv hη hη'] at h2
  simp only [norm_mul, norm_neg, norm_I, one_mul] at h2
  nlinarith

lemma sinh_strip (u l : ℝ) : Complex.sinh (u + l * I) =
    ((Real.sinh u * Real.cos l : ℝ) : ℂ) + ((Real.cosh u * Real.sin l : ℝ) : ℂ) * I := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  push_cast; ring

lemma im_sinh_strip {u l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ Real.pi) :
    0 ≤ (Complex.sinh (u + l * I)).im := by
  rw [sinh_strip, add_im, ofReal_im, zero_add, im_ofReal_mul, I_im, mul_one]
  exact mul_nonneg (Real.cosh_pos u).le (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1)

lemma sq_le_norm_sinh (u l : ℝ) : u ^ 2 ≤ ‖Complex.sinh (u + l * I)‖ ^ 2 := by
  have h : ‖Complex.sinh (u + l * I)‖ ^ 2 = Real.sinh u ^ 2 + Real.sin l ^ 2 := by
    rw [sinh_strip, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    nlinarith [Real.sin_sq_add_cos_sq l, Real.cosh_sq u]
  have h2 : |u| ≤ |Real.sinh u| := by
    rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.mpr (abs_nonneg u)
  rw [h]
  nlinarith [sq_le_sq.mpr h2, sq_nonneg (Real.sin l)]

/-- `μ sinh(θ + iλ - s)` lies in the closed upper half plane, with modulus at least `μ|θ - s|`. -/
lemma strip_arg {μ : ℝ} (hμ : 0 < μ) (θ s : ℝ) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ Real.pi) :
    0 ≤ ((μ : ℂ) * Complex.sinh (θ + l * I - s)).im ∧
      μ ^ 2 * (θ - s) ^ 2 ≤ ‖(μ : ℂ) * Complex.sinh (θ + l * I - s)‖ ^ 2 := by
  rw [show (θ : ℂ) + l * I - s = ((θ - s : ℝ) : ℂ) + l * I by push_cast; ring]
  refine ⟨?_, ?_⟩
  · rw [im_ofReal_mul]; exact mul_nonneg hμ.le (im_sinh_strip h0 h1)
  · rw [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left (sq_le_norm_sinh _ _) (sq_nonneg μ)

lemma exp_neg_sq_le {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Real.exp (-(b * x ^ 2)) ≤ (1 + 1 / b) * (1 + x ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  have h1 := Real.add_one_le_exp (b * x ^ 2)
  have h2 : (b * x ^ 2 + 1) * (1 + 1 / b) = 1 + x ^ 2 + (b * x ^ 2 + 1 / b) := by
    field_simp; ring
  have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 + 1 / b)
  have h4 : 0 ≤ b * x ^ 2 + 1 / b := by positivity
  linarith

lemma norm_gss (τ x l : ℝ) : ‖gss τ (x + l * I)‖
    = Real.exp (l ^ 2 / (2 * τ ^ 2)) * Real.exp (-(1 / (2 * τ ^ 2) * x ^ 2)) := by
  unfold gss
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  rw [show (2 * (τ : ℂ) ^ 2) = ((2 * τ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
  simp only [sq, neg_re, mul_re, add_re, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

/-- The rapidity profile continued to complex rapidity. -/
noncomputable def cwave (G : ℝ → ℂ) (η : ℝ → ℝ) (μ : ℝ) (z : ℂ) : ℂ :=
  ∫ s : ℝ, G s * lap η (μ * Complex.sinh (z - s))

lemma differentiable_cwave {G : ℝ → ℂ} (hG : Continuous G) (hG' : HasCompactSupport G)
    {η : ℝ → ℝ} (hη : Continuous η) (hη' : HasCompactSupport η) (μ : ℝ) :
    Differentiable ℂ (cwave G η μ) := by
  have dl := differentiable_lap hη hη'
  have c1 : Continuous (lap η) := dl.continuous
  have c2 : Continuous (deriv (lap η)) := (dl.contDiff (n := 1)).continuous_deriv le_rfl
  refine differentiable_weighted hG hG' (F := fun z s => lap η (μ * Complex.sinh (z - s)))
    (F' := fun z s => deriv (lap η) (μ * Complex.sinh (z - s)) * (μ * Complex.cosh (z - s)))
    (c1.comp (by fun_prop)) ((c2.comp (by fun_prop)).mul (by fun_prop)) fun z s => ?_
  have h : HasDerivAt (fun z : ℂ => (μ : ℂ) * Complex.sinh (z - s))
      (μ * Complex.cosh (z - s)) z := by
    simpa using (((hasDerivAt_id z).sub_const (s : ℂ)).csinh).const_mul (μ : ℂ)
  exact (dl _).hasDerivAt.comp z h

/-- Quadratic decay of the continued rapidity profile, uniformly on the strip. -/
lemma exists_cwave_decay {G : ℝ → ℂ} (hG : Continuous G) (hG' : HasCompactSupport G)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hη' : HasCompactSupport η)
    (hη0 : tsupport η ⊆ Set.Ioi 0) {μ : ℝ} (hμ : 0 < μ) :
    ∃ C, 0 ≤ C ∧ ∀ θ l : ℝ, 0 ≤ l → l ≤ Real.pi →
      ‖cwave G η μ (θ + l * I)‖ ≤ C * (1 + θ ^ 2)⁻¹ := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_lap_decay hη hη' hη0
  obtain ⟨R, hR⟩ := hG'.isCompact.exists_bound_of_continuousOn (f := fun x : ℝ => x) continuousOn_id
  set A : ℝ := 2 * (1 + R ^ 2) * (1 + 1 / μ ^ 2) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨(∫ s, ‖G s‖) * (A * C₀), by positivity, fun θ l h0 h1 => ?_⟩
  unfold cwave
  rw [mul_assoc, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hG.integrable_of_hasCompactSupport hG').norm.mul_const _)
    (ae_of_all _ fun s => ?_)
  rw [norm_mul]
  by_cases hs : s ∈ tsupport G
  · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    obtain ⟨q0, q1⟩ := strip_arg hμ θ s h0 h1
    have q2 := hC _ q0
    set q : ℂ := (μ : ℂ) * Complex.sinh (θ + l * I - s)
    have hsR : s ^ 2 ≤ R ^ 2 := by
      have := hR s hs
      rw [Real.norm_eq_abs] at this
      exact sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
    have a1 : 1 + (θ - s) ^ 2 ≤ (1 + 1 / μ ^ 2) * (1 + ‖q‖ ^ 2) := by
      have e : (1 + 1 / μ ^ 2) * (1 + μ ^ 2 * (θ - s) ^ 2)
          = 1 + (θ - s) ^ 2 + (1 / μ ^ 2 + μ ^ 2 * (θ - s) ^ 2) := by field_simp; ring
      have e' : 0 ≤ 1 / μ ^ 2 + μ ^ 2 * (θ - s) ^ 2 := by positivity
      have e'' : (1 + 1 / μ ^ 2) * (1 + μ ^ 2 * (θ - s) ^ 2) ≤ (1 + 1 / μ ^ 2) * (1 + ‖q‖ ^ 2) := by
        gcongr
      linarith
    have a2 : 1 + θ ^ 2 ≤ 2 * (1 + R ^ 2) * (1 + (θ - s) ^ 2) := by
      nlinarith [sq_nonneg (θ - 2 * s), mul_nonneg (sq_nonneg R) (sq_nonneg (θ - s))]
    have a3 : 1 + θ ^ 2 ≤ A * (1 + ‖q‖ ^ 2) := by
      rw [hA, mul_assoc]
      exact a2.trans (mul_le_mul_of_nonneg_left a1 (by positivity))
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc ‖lap η q‖ * (1 + θ ^ 2) ≤ ‖lap η q‖ * (A * (1 + ‖q‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left a3 (norm_nonneg _)
      _ = A * (‖lap η q‖ * (1 + ‖q‖ ^ 2)) := by ring
      _ ≤ A * C₀ := mul_le_mul_of_nonneg_left q2 hA0
  · simp [image_eq_zero_of_notMem_tsupport hs]

lemma conj_lap (η : ℝ → ℝ) (r : ℝ) : conj (lap η (r : ℂ)) = lap η ((-r : ℝ) : ℂ) := by
  unfold lap
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [map_mul, ← Complex.exp_conj, conj_I, conj_ofReal]
  push_cast; ring_nf

lemma conj_bar_wave (P : Packet) (μ θ : ℝ) : conj (P.bar.wave μ θ)
    = ∫ s : ℝ, P.G s * lap P.η ((-P.σ * μ * Real.sinh (θ - s) : ℝ) : ℂ) := by
  unfold Packet.wave
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [Packet.bar, map_mul, conj_conj, conj_lap, neg_mul]

lemma wave_real (G : ℝ → ℂ) (η : ℝ → ℝ) (μ θ : ℝ) :
    ∫ s : ℝ, G s * lap η ((1 * μ * Real.sinh (θ - s) : ℝ) : ℂ) = cwave G η μ θ := by
  unfold cwave
  push_cast; simp only [one_mul]

lemma wave_shift (G : ℝ → ℂ) (η : ℝ → ℝ) (μ θ : ℝ) :
    ∫ s : ℝ, G s * lap η ((-1 * μ * Real.sinh (θ - s) : ℝ) : ℂ)
      = cwave G η μ (θ + Real.pi * I) := by
  unfold cwave
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only
  rw [show (θ : ℂ) + Real.pi * I - s = (θ - s) + Real.pi * I by ring, Complex.sinh_add_pi_mul_I]
  push_cast; ring_nf

/-- The integrand of both sides of the locality identity. -/
noncomputable def psi (P P' : Packet) (μ : ℝ) (z : ℂ) : ℂ :=
  cexp (I * (P'.e * μ * Complex.sinh z)) * cwave P.G P.η μ z * cwave P'.G P'.η μ z

lemma psi_shift (P P' : Packet) (he' : 0 ≤ P'.e) {μ : ℝ} (hμ : 0 < μ) :
    ∫ θ : ℝ, psi P P' μ θ = ∫ θ : ℝ, psi P P' μ (θ + Real.pi * I) := by
  obtain ⟨C, hC, h⟩ := exists_cwave_decay P.hG.continuous P.hG' P.hη P.hη' P.hη0 hμ
  obtain ⟨C', hC', h'⟩ := exists_cwave_decay P'.hG.continuous P'.hG' P'.hη P'.hη' P'.hη0 hμ
  refine contour_shift (C := C * C') ?_ fun x l h0 h1 => ?_
  · refine Differentiable.mul (Differentiable.mul (by fun_prop) ?_) ?_
    · exact differentiable_cwave P.hG.continuous P.hG' P.hη.continuous P.hη' μ
    · exact differentiable_cwave P'.hG.continuous P'.hG' P'.hη.continuous P'.hη' μ
  · have e1 : ‖cexp (I * (P'.e * μ * Complex.sinh (x + l * I)))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff, ← ofReal_mul, I_mul_re, im_ofReal_mul]
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg he' hμ.le) (im_sinh_strip h0 h1))
    have e2 : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
    have e3 : ‖cwave P'.G P'.η μ (x + l * I)‖ ≤ C' :=
      (h' x l h0 h1).trans (mul_le_of_le_one_right hC' e2)
    unfold psi
    rw [norm_mul, norm_mul]
    calc _ ≤ 1 * (C * (1 + x ^ 2)⁻¹) * C' := by
          gcongr
          exact h x l h0 h1
      _ = _ := by ring

lemma mu_neg (m : ℝ) (k : ℝ × ℝ) : mu m (-k) = mu m k := by simp [mu]

end Exact

open Exact

set_option linter.unusedVariables false in
/-- Packets of opposite transverse charge are orthogonal. -/
theorem ampInner_charge {m : ℝ} (hm : 0 < m) (P P' : Packet) (hP : P.ζ = zeta0)
    (hP' : P'.ζ = fun z => conj (zeta0 z)) : ampInner m P P' = 0 ∧ ampInner m P' P = 0 := by
  have h : ∀ k : ℝ × ℝ, zhat P.ζ (-k.2, k.1) = I * zhat P.ζ k := by
    rw [hP]; exact zhat_zeta0_rot
  have h' : ∀ k : ℝ × ℝ, zhat P'.ζ (-k.2, k.1) = -I * zhat P'.ζ k := by
    rw [hP']; exact zhat_conj_zeta0_rot
  exact ⟨ampInner_eq_zero h h' (by simp), ampInner_eq_zero h' h (by simp)⟩

/-- Contour shift by `iπ` in the rapidity variable `s`. -/
theorem shift1 {τ : ℝ} (hτ : 0 < τ) {η : ℝ → ℝ} (hη : Continuous η) (hη' : HasCompactSupport η)
    (hη0 : tsupport η ⊆ Set.Ioi 0) {μ : ℝ} (hμ : 0 < μ) (p θ : ℝ) :
    ∫ s : ℝ, gss τ s * cexp (I * ((p * s : ℝ) : ℂ)) * lap η ((-1 * μ * Real.sinh (θ - s) : ℝ) : ℂ)
      = (Real.exp (-(Real.pi * p)) : ℂ) * ∫ s : ℝ, gss τ (s + I * Real.pi)
        * cexp (I * ((p * s : ℝ) : ℂ)) * lap η ((1 * μ * Real.sinh (θ - s) : ℝ) : ℂ) := by
  set f : ℂ → ℂ := fun z => gss τ z * cexp (I * (p * z)) * lap η (μ * Complex.sinh (z - θ)) with hf
  have df : Differentiable ℂ f := by
    refine Differentiable.mul (Differentiable.mul ?_ ?_) ?_
    · unfold gss; fun_prop
    · fun_prop
    · exact (differentiable_lap hη hη').comp (by fun_prop)
  have hb : 0 < 1 / (2 * τ ^ 2) := by positivity
  have key := contour_shift df (C := Real.exp (Real.pi ^ 2 / (2 * τ ^ 2)) * Real.exp (|p| * Real.pi)
    * (∫ y, ‖η y‖) * (1 + 1 / (1 / (2 * τ ^ 2)))) fun x l h0 h1 => by
    have e1 : Real.exp (l ^ 2 / (2 * τ ^ 2)) ≤ Real.exp (Real.pi ^ 2 / (2 * τ ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      gcongr
    have e2 : ‖cexp (I * (p * (x + l * I)))‖ ≤ Real.exp (|p| * Real.pi) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have : (I * (p * (x + l * I))).re = -p * l := by simp
      rw [this]
      exact (mul_le_mul_of_nonneg_right (neg_le_abs p) h0).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg p))
    have e3 : ‖lap η (μ * Complex.sinh (x + l * I - θ))‖ ≤ ∫ y, ‖η y‖ :=
      norm_lap_le hη hη' hη0 (strip_arg hμ x θ h0 h1).1
    have e4 := exp_neg_sq_le hb x
    calc ‖f (x + l * I)‖
        = Real.exp (l ^ 2 / (2 * τ ^ 2)) * Real.exp (-(1 / (2 * τ ^ 2) * x ^ 2))
          * ‖cexp (I * (p * (x + l * I)))‖ * ‖lap η (μ * Complex.sinh (x + l * I - θ))‖ := by
          rw [hf]; simp only [norm_mul, norm_gss]
      _ ≤ Real.exp (Real.pi ^ 2 / (2 * τ ^ 2)) * ((1 + 1 / (1 / (2 * τ ^ 2))) * (1 + x ^ 2)⁻¹)
          * Real.exp (|p| * Real.pi) * (∫ y, ‖η y‖) := by gcongr
      _ = _ := by ring
  have l0 : ∀ s : ℝ, gss τ s * cexp (I * ((p * s : ℝ) : ℂ))
      * lap η ((-1 * μ * Real.sinh (θ - s) : ℝ) : ℂ) = f s := fun s => by
    have : ((-1 * μ * Real.sinh (θ - s) : ℝ) : ℂ) = μ * Complex.sinh (s - θ) := by
      rw [← neg_sub (θ : ℂ), Complex.sinh_neg]; push_cast; ring
    rw [this, hf]; push_cast; rfl
  have l1 : ∀ s : ℝ, (Real.exp (-(Real.pi * p)) : ℂ) * (gss τ (s + I * Real.pi)
      * cexp (I * ((p * s : ℝ) : ℂ)) * lap η ((1 * μ * Real.sinh (θ - s) : ℝ) : ℂ))
      = f (s + Real.pi * I) := fun s => by
    have h1 : ((1 * μ * Real.sinh (θ - s) : ℝ) : ℂ)
        = μ * Complex.sinh (s + Real.pi * I - θ) := by
      rw [show (s : ℂ) + Real.pi * I - θ = -(θ - s) + Real.pi * I by ring,
        Complex.sinh_add_pi_mul_I, Complex.sinh_neg]
      push_cast; ring
    have h2 : cexp (I * (p * (s + Real.pi * I)))
        = (Real.exp (-(Real.pi * p)) : ℂ) * cexp (I * ((p * s : ℝ) : ℂ)) := by
      rw [ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      linear_combination ((p : ℂ) * Real.pi) * I_sq
    rw [h1, hf]
    simp only
    rw [h2, mul_comm I (Real.pi : ℂ)]; ring
  rw [← integral_const_mul]
  simp only [l0, l1]
  exact key

/-- The same contour shift, in the opposite direction. -/
theorem shift2 {τ : ℝ} (hτ : 0 < τ) {η : ℝ → ℝ} (hη : Continuous η) (hη' : HasCompactSupport η)
    (hη0 : tsupport η ⊆ Set.Ioi 0) {μ : ℝ} (hμ : 0 < μ) (p θ : ℝ) :
    ∫ s : ℝ, gss τ (s + I * Real.pi) * cexp (I * ((-p * s : ℝ) : ℂ))
        * lap η ((1 * μ * Real.sinh (θ - s) : ℝ) : ℂ)
      = (Real.exp (-(Real.pi * p)) : ℂ) * ∫ s : ℝ, gss τ s
        * cexp (I * ((-p * s : ℝ) : ℂ)) * lap η ((-1 * μ * Real.sinh (θ - s) : ℝ) : ℂ) := by
  rw [shift1 hτ hη hη' hη0 hμ (-p) θ, ← mul_assoc, ← ofReal_mul, ← Real.exp_add]
  simp

/-- Locality: packets in opposite wedges have commuting fields. -/
theorem ampInner_local {m : ℝ} (hm : 0 < m) (P P' : Packet) (hσ : P.σ = -1) (he : P.e = 0)
    (hσ' : P'.σ = 1) (he' : 0 ≤ P'.e) : ampInner m P.bar P' = ampInner m P'.bar P := by
  unfold ampInner
  congr 1
  rw [← integral_neg_eq_self (fun k : ℝ × ℝ => ∫ θ : ℝ, conj (P'.bar.amp m k θ) * P.amp m k θ)]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  have hμ : 0 < mu m k := Real.sqrt_pos.mpr (by positivity)
  have l0 : ∀ θ : ℝ, conj (P.bar.amp m k θ) * P'.amp m k θ
      = zhat P.ζ (-k) * zhat P'.ζ k * psi P P' (mu m k) θ := fun θ => by
    have w1 : conj (P.bar.wave (mu m k) θ) = cwave P.G P.η (mu m k) θ := by
      rw [conj_bar_wave, hσ, neg_neg, wave_real]
    have w2 : P'.wave (mu m k) θ = cwave P'.G P'.η (mu m k) θ := by
      rw [Packet.wave, hσ', wave_real]
    have z1 : conj (zhat P.bar.ζ k) = zhat P.ζ (-k) := conj_zhat P.ζ k
    have e1 : P.bar.e = 0 := he
    simp only [Packet.amp, map_mul, w1, w2, z1, e1, psi]
    push_cast; simp only [zero_mul, mul_zero, Complex.exp_zero, map_one]; ring
  have l1 : ∀ θ : ℝ, conj (P'.bar.amp m (-k) θ) * P.amp m (-k) θ
      = zhat P.ζ (-k) * zhat P'.ζ k * psi P P' (mu m k) (θ + Real.pi * I) := fun θ => by
    have w1 : conj (P'.bar.wave (mu m k) θ) = cwave P'.G P'.η (mu m k) (θ + Real.pi * I) := by
      rw [conj_bar_wave, hσ', wave_shift]
    have w2 : P.wave (mu m k) θ = cwave P.G P.η (mu m k) (θ + Real.pi * I) := by
      rw [Packet.wave, hσ, wave_shift]
    have z1 : conj (zhat P'.bar.ζ (-k)) = zhat P'.ζ k := by
      have h := conj_zhat P'.ζ (-k)
      rw [neg_neg] at h; exact h
    have e1 : P'.bar.e = P'.e := rfl
    have x1 : conj (cexp (I * ((P'.e * mu m k * Real.sinh θ : ℝ) : ℂ)))
        = cexp (I * (P'.e * mu m k * Complex.sinh (θ + Real.pi * I))) := by
      rw [← Complex.exp_conj, map_mul, conj_I, conj_ofReal, Complex.sinh_add_pi_mul_I]
      push_cast; ring_nf
    simp only [Packet.amp, map_mul, mu_neg, w1, w2, z1, e1, x1, he, psi]
    push_cast; simp only [zero_mul, mul_zero, Complex.exp_zero]; ring
  simp only [l0, l1, integral_const_mul, psi_shift P P' he' hμ]

end N16
