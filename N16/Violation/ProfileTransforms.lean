import N16.Violation.ThreePackets

/-!
# Fourier transforms of the profiles

Decay and inversion for `lap` of smooth compactly supported functions, the transverse transform of
`zeta0`, and elementary inequalities for the wave integral.

Paper: Section 5.
-/

open scoped ComplexConjugate ContDiff FourierTransform SchwartzMap
open VacuumBellSeparation Complex MeasureTheory Filter Topology

namespace N16

/-- `lap` of a real smooth compactly supported function on the real axis is a Fourier transform. -/
lemma lap_eq_fourier (φ : ℝ → ℝ) (q : ℝ) :
    lap φ (q : ℂ) = 𝓕 (fun y : ℝ => (φ y : ℂ)) (-(q / (2 * Real.pi))) := by
  rw [Real.fourier_eq']
  unfold lap
  congr 1; ext y
  rw [smul_eq_mul, mul_comm]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

lemma lap_continuous {φ : ℝ → ℝ} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) :
    Continuous fun q : ℝ => lap φ (q : ℂ) := by
  have hc : HasCompactSupport (fun y : ℝ => (φ y : ℂ)) :=
      h2.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  let T : 𝓢(ℝ, ℂ) := hc.toSchwartzMap (contDiff_ofReal'.comp h1)
  have : (fun q : ℝ => lap φ (q : ℂ)) = fun q => (𝓕 T : 𝓢(ℝ, ℂ)) (-(q / (2 * Real.pi))) := by
    ext q; rw [lap_eq_fourier]; rfl
  rw [this]
  exact (SchwartzMap.continuous _).comp (by fun_prop)

lemma lap_decay {φ : ℝ → ℝ} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, ‖lap φ (q : ℂ)‖ ≤ C / (1 + q ^ 2) ^ 2 := by
  have hc : HasCompactSupport (fun y : ℝ => (φ y : ℂ)) :=
      h2.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  let T : 𝓢(ℝ, ℂ) := hc.toSchwartzMap (contDiff_ofReal'.comp h1)
  obtain ⟨C0, hC0, h0⟩ := (𝓕 T : 𝓢(ℝ, ℂ)).decay 0 0
  obtain ⟨C4, hC4, h4⟩ := (𝓕 T : 𝓢(ℝ, ℂ)).decay 4 0
  have hp := Real.pi_gt_three
  refine ⟨2 * C0 + 2 * (2 * Real.pi) ^ 4 * C4, by positivity, fun q => ?_⟩
  have e : lap φ (q : ℂ) = (𝓕 T : 𝓢(ℝ, ℂ)) (-(q / (2 * Real.pi))) := by rw [lap_eq_fourier]; rfl
  have a := h0 (-(q / (2 * Real.pi)))
  have b := h4 (-(q / (2 * Real.pi)))
  rw [norm_iteratedFDeriv_zero, ← e] at a b
  rw [pow_zero, one_mul] at a
  have b' : q ^ 4 * ‖lap φ (q : ℂ)‖ ≤ (2 * Real.pi) ^ 4 * C4 := by
    have : ‖-(q / (2 * Real.pi))‖ ^ 4 = q ^ 4 / (2 * Real.pi) ^ 4 := by
      rw [norm_neg, Real.norm_eq_abs, ← abs_pow, div_pow, abs_of_nonneg (by positivity)]
    rw [this, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at b
    linarith
  rw [le_div_iff₀ (by positivity)]
  have hn := norm_nonneg (lap φ (q : ℂ))
  nlinarith [mul_nonneg hn (sq_nonneg (q ^ 2 - 1))]

lemma lap_inversion {φ : ℝ → ℝ} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) (x : ℝ) :
    ∫ q : ℝ, cexp (-(I * ((x * q : ℝ) : ℂ))) * lap φ (q : ℂ) = 2 * Real.pi * φ x := by
  have hc : HasCompactSupport (fun y : ℝ => (φ y : ℂ)) :=
      h2.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  let T : 𝓢(ℝ, ℂ) := hc.toSchwartzMap (contDiff_ofReal'.comp h1)
  have hT : 𝓕⁻ (𝓕 (T : ℝ → ℂ)) x = φ x := by
    have := T.continuous.fourierInv_fourier_eq T.integrable
      (by rw [← SchwartzMap.fourier_coe]; exact SchwartzMap.integrable _)
    rw [this]; rfl
  rw [Real.fourierInv_eq'] at hT
  have key := Measure.integral_comp_div
      (fun v : ℝ => cexp (((2 * Real.pi * inner ℝ v x : ℝ) : ℂ) * I) • 𝓕 (T : ℝ → ℂ) v)
    (-(2 * Real.pi))
  rw [hT] at key
  have hp := Real.pi_pos
  rw [abs_neg, abs_of_pos (by positivity)] at key
  rw [real_smul] at key
  push_cast at key
  rw [← key]
  congr 1; ext q
  rw [lap_eq_fourier, smul_eq_mul]
  have hp' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  congr 2
  · simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    field_simp
  · rw [div_neg]; rfl

/-- The odd profile `x β(x)`. -/
noncomputable def xbeta (x : ℝ) : ℝ := x * beta0 x

lemma contDiff_xbeta : ContDiff ℝ ∞ xbeta := contDiff_id.mul beta0.contDiff
lemma hasCompactSupport_xbeta : HasCompactSupport xbeta := beta0.hasCompactSupport.mul_left

lemma zhat_zeta0 (k : ℝ × ℝ) : zhat zeta0 k =
    lap xbeta ((-k.1 : ℝ) : ℂ) * lap beta0 ((-k.2 : ℝ) : ℂ)
      + I * (lap beta0 ((-k.1 : ℝ) : ℂ) * lap xbeta ((-k.2 : ℝ) : ℂ)) := by
  have hi : ∀ {φ : ℝ → ℝ} (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ) (q : ℝ),
      Integrable fun y : ℝ => (φ y : ℂ) * cexp (I * (q : ℂ) * y) := fun h1 h2 q =>
    Continuous.integrable_of_hasCompactSupport
      ((continuous_ofReal.comp h1.continuous).mul (by fun_prop))
      ((h2.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)).mul_right)
  unfold lap
  rw [← integral_prod_mul, ← integral_prod_mul, ← integral_const_mul, ← integral_add]
  · unfold zhat
    rw [← Measure.volume_eq_prod]
    congr 1; ext z
    have : cexp (-(I * ((k.1 * z.1 + k.2 * z.2 : ℝ) : ℂ)))
        = cexp (I * ((-k.1 : ℝ) : ℂ) * z.1) * cexp (I * ((-k.2 : ℝ) : ℂ) * z.2) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]
    simp only [zeta0, xbeta]
    push_cast
    ring
  · exact (hi contDiff_xbeta hasCompactSupport_xbeta _).mul_prod
      (hi beta0.contDiff beta0.hasCompactSupport _)
  · exact ((hi beta0.contDiff beta0.hasCompactSupport _).mul_prod
      (hi contDiff_xbeta hasCompactSupport_xbeta _)).const_mul _

lemma zhat_zeta0_continuous : Continuous (zhat zeta0) := by
  have h : zhat zeta0 = fun k => _ := funext zhat_zeta0
  rw [h]
  have h1 := lap_continuous contDiff_xbeta hasCompactSupport_xbeta
  have h2 := lap_continuous beta0.contDiff beta0.hasCompactSupport
  have a1 := h1.comp (continuous_fst (X := ℝ) (Y := ℝ)).neg
  have a2 := h1.comp (continuous_snd (X := ℝ) (Y := ℝ)).neg
  have b1 := h2.comp (continuous_fst (X := ℝ) (Y := ℝ)).neg
  have b2 := h2.comp (continuous_snd (X := ℝ) (Y := ℝ)).neg
  exact (a1.mul b2).add (continuous_const.mul (b1.mul a2))

lemma zhat_zeta0_sq_integrable : Integrable fun k => ‖zhat zeta0 k‖ ^ 2 := by
  obtain ⟨C1, h1, H1⟩ := lap_decay contDiff_xbeta hasCompactSupport_xbeta
  obtain ⟨C2, h2, H2⟩ := lap_decay beta0.contDiff beta0.hasCompactSupport
  have hg : Integrable fun k : ℝ × ℝ => (2 * C1 * C2) ^ 2 * ((1 + k.1 ^ 2)⁻¹ * (1 + k.2 ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul _
  refine hg.mono' (zhat_zeta0_continuous.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have b1 : ∀ (C q : ℝ), 0 < C → C / (1 + (-q) ^ 2) ^ 2 ≤ C / (1 + q ^ 2) := fun C q hC => by
    rw [neg_sq]
    exact div_le_div_of_nonneg_left hC.le (by positivity)
        (by nlinarith [sq_nonneg q, sq_nonneg (q^2)])
  have A1 := (H1 (-k.1)).trans (b1 _ _ h1)
  have A2 := (H1 (-k.2)).trans (b1 _ _ h1)
  have B1 := (H2 (-k.1)).trans (b1 _ _ h2)
  have B2 := (H2 (-k.2)).trans (b1 _ _ h2)
  have hn : ‖zhat zeta0 k‖ ≤ (2 * C1 * C2) * ((1 + k.1 ^ 2)⁻¹ * (1 + k.2 ^ 2)⁻¹) := by
    rw [zhat_zeta0]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul]
    refine (add_le_add (mul_le_mul A1 B2 (norm_nonneg _) (by positivity))
      (mul_le_mul B1 A2 (norm_nonneg _) (by positivity))).trans (le_of_eq ?_)
    field_simp
    ring
  have u : (1 + k.1 ^ 2)⁻¹ * (1 + k.2 ^ 2)⁻¹ ≤ 1 :=
    mul_le_one₀ (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg k.1])) (by positivity)
      (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg k.2]))
  have v : 0 ≤ (1 + k.1 ^ 2)⁻¹ * (1 + k.2 ^ 2)⁻¹ := by positivity
  calc ‖zhat zeta0 k‖ ^ 2 ≤ ((2 * C1 * C2) * ((1 + k.1 ^ 2)⁻¹ * (1 + k.2 ^ 2)⁻¹)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ _ := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith

lemma zhat_conj_zeta0 (k : ℝ × ℝ) : zhat (fun z => conj (zeta0 z)) k = conj (zhat zeta0 (-k)) := by
  unfold zhat
  rw [← integral_conj]
  congr 1; ext z
  rw [map_mul, ← Complex.exp_conj, map_neg, map_mul, conj_I, conj_ofReal]
  congr 2
  simp only [Prod.fst_neg, Prod.snd_neg]
  push_cast; ring

lemma beta0_support {x : ℝ} (h : 1 ≤ |x|) : beta0 x = 0 :=
  beta0.zero_of_le_dist (by simpa [beta0, Real.dist_eq] using h)

lemma zhat_zeta0_axis {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : zhat zeta0 (t, 0) ≠ 0 := by
  have hb : lap beta0 ((-0 : ℝ) : ℂ) = ((∫ y, beta0 y : ℝ) : ℂ) := by
    unfold lap; rw [← integral_complex_ofReal]; congr 1; ext y; simp
  have hx : lap xbeta ((-0 : ℝ) : ℂ) = 0 := by
    have e : lap xbeta ((-0 : ℝ) : ℂ) = ((∫ y, xbeta y : ℝ) : ℂ) := by
      unfold lap; rw [← integral_complex_ofReal]; congr 1; ext y; simp
    have o : ∫ y, xbeta y = -∫ y, xbeta y := by
      conv_lhs => rw [← integral_neg_eq_self]
      rw [← integral_neg]; congr 1; ext y; simp [xbeta, beta0.neg]
    rw [e, show ∫ y, xbeta y = 0 by linarith]; simp
  have hbpos : 0 < ∫ y, beta0 y := beta0.integral_pos
  have him : (lap xbeta ((-t : ℝ) : ℂ)).im = -∫ y, xbeta y * Real.sin (t * y) := by
    unfold lap
    have hi : Integrable fun y : ℝ => (xbeta y : ℂ) * cexp (I * ((-t : ℝ) : ℂ) * y) :=
      Continuous.integrable_of_hasCompactSupport
        ((continuous_ofReal.comp contDiff_xbeta.continuous).mul (by fun_prop))
        ((hasCompactSupport_xbeta.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)).mul_right)
    have := (imCLM.integral_comp_comm hi).symm
    simp only [imCLM_apply] at this
    rw [this, ← integral_neg]
    congr 1; ext y
    have e : I * ((-t : ℝ) : ℂ) * (y : ℂ) = ((-(t * y) : ℝ) : ℂ) * I := by push_cast; ring
    rw [im_ofReal_mul, e, exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  have hpos : 0 < ∫ y, xbeta y * Real.sin (t * y) := by
    have hc : Continuous fun y => xbeta y * Real.sin (t * y) :=
      contDiff_xbeta.continuous.mul (by fun_prop)
    have hs : HasCompactSupport fun y => xbeta y * Real.sin (t * y) :=
        hasCompactSupport_xbeta.mul_right
    refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs (x := 1 / 4) (fun y => ?_) ?_
    · by_cases hy : 1 ≤ |y|
      · simp [xbeta, beta0_support hy]
      · have hy' := abs_lt.mp (not_le.mp hy)
        have hb := beta0.nonneg (x := y)
        have hp := Real.pi_gt_three
        have : 0 ≤ y * Real.sin (t * y) := by
          rcases le_total 0 y with h | h
          · exact mul_nonneg h (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))
          · refine mul_nonneg_of_nonpos_of_nonpos h (Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_)
            · exact mul_nonpos_of_nonneg_of_nonpos h0.le h
            · nlinarith
        show 0 ≤ y * beta0 y * Real.sin (t * y)
        nlinarith
    · have : beta0 (1 / 4) = 1 := beta0.one_of_mem_closedBall (by
        simp only [beta0, Metric.mem_closedBall, Real.dist_eq]; norm_num)
      have hs : 0 < Real.sin (t * (1 / 4)) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_gt_three])
      rw [xbeta, this]; positivity
  rw [zhat_zeta0]
  simp only [hb, hx, mul_zero, add_zero]
  refine mul_ne_zero (fun h => ?_) (by exact_mod_cast hbpos.ne')
  rw [h] at him
  simp at him
  linarith

lemma lap_etaY {Y : ℝ} (hY : 0 < Y) (q : ℝ) :
    lap (etaY Y) (q : ℂ) = Y * lap eta0 ((Y * q : ℝ) : ℂ) := by
  unfold lap
  have := Measure.integral_comp_div (fun y : ℝ => (eta0 y : ℂ) * cexp (I * ((Y * q : ℝ) : ℂ) * y)) Y
  rw [abs_of_pos hY, real_smul] at this
  rw [← this]
  congr 1; ext y
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  unfold etaY
  congr 2
  push_cast; field_simp

/-- The value of the limiting `t`-integral. -/
lemma lap_eta0_transform {μ : ℝ} (hμ : 0 < μ) (m : ℝ) {b σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∫ t : ℝ, cexp (-(I * ((b * m * t : ℝ) : ℂ))) * lap eta0 ((σ * μ * t : ℝ) : ℂ)
      = ((2 * Real.pi / μ * eta0 (b * σ * (m / μ)) : ℝ) : ℂ) := by
  have hs : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hs0 : σ ≠ 0 := by rintro rfl; norm_num at hs
  have := Measure.integral_comp_mul_left
    (fun q : ℝ => cexp (-(I * ((b * σ * (m / μ) * q : ℝ) : ℂ))) * lap eta0 (q : ℂ)) (σ * μ)
  rw [lap_inversion eta0.contDiff eta0.hasCompactSupport] at this
  have ha : |(σ * μ)⁻¹| = μ⁻¹ := by
    rw [abs_inv, abs_mul, abs_of_pos hμ]
    rcases hσ with h | h <;> rw [h] <;> simp
  rw [ha, real_smul] at this
  rw [show ((2 * Real.pi / μ * eta0 (b * σ * (m / μ)) : ℝ) : ℂ)
      = ((μ⁻¹ : ℝ) : ℂ) * (2 * Real.pi * eta0 (b * σ * (m / μ)) : ℂ) by push_cast; ring, ← this]
  congr 1; ext t
  congr 5
  have : b * σ * (m / μ) * (σ * μ * t) = b * m * t * (σ * σ) * (μ / μ) := by ring
  rw [this, hs, div_self hμ.ne']; ring

lemma mu_ge (m : ℝ) (k : ℝ × ℝ) : m ≤ mu m k :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg k.1, sq_nonneg k.2])

lemma mu_continuous (m : ℝ) : Continuous (mu m) := by unfold mu; fun_prop

/-- `|x| ≤ |sinh x|`. -/
lemma abs_le_abs_sinh (x : ℝ) : |x| ≤ |Real.sinh x| := by
  rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.mpr (abs_nonneg x)

lemma sq_le_sq_sinh {m ν Y u : ℝ} (hm : 0 < m) (hν : m ≤ |ν|) (hY : 0 < Y) :
    (m * (Y * u)) ^ 2 ≤ (Y * (ν * Real.sinh u)) ^ 2 := by
  rw [sq_le_sq, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hm, abs_of_pos hY]
  have := mul_le_mul hν (abs_le_abs_sinh u) (abs_nonneg _) (abs_nonneg _)
  nlinarith

/-- Peetre type inequality. -/
lemma peetre (θ u : ℝ) : 1 / (1 + (θ - u) ^ 2) ≤ 2 * (1 + u ^ 2) / (1 + θ ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (θ - 2 * u), mul_nonneg (sq_nonneg u) (sq_nonneg (θ - u))]

/-- The wave integral after the substitution `s = θ - t / Y`. -/
lemma wave_subst {Y : ℝ} (hY : 0 < Y) (F : ℝ → ℂ) (ν θ : ℝ) :
    ∫ s : ℝ, F s * lap (etaY Y) ((ν * Real.sinh (θ - s) : ℝ) : ℂ)
      = ∫ t : ℝ, F (θ - t / Y) * lap eta0 ((Y * (ν * Real.sinh (t / Y)) : ℝ) : ℂ) := by
  have h1 := Measure.integral_comp_div (fun u : ℝ => F (θ - u) *
    lap eta0 ((Y * (ν * Real.sinh u) : ℝ) : ℂ)) Y
  rw [h1, ← integral_sub_left_eq_self _ volume θ, abs_of_pos hY, real_smul, ← integral_const_mul]
  congr 1; ext u
  rw [lap_etaY hY, sub_sub_cancel]; ring

end N16
