import N16.Violation.ProfileTransforms

/-!
# The profile limit and dominated convergence

`core` is the wave integral after `s = θ - t / Y` with its phase removed; `core_lim` is its
uniformly dominated limit, `cut_error` the effect of the cutoff relative to `ε`,
    `Lim.inner` the limit of the
inner products.

Paper: Section 5.
-/

open scoped ComplexConjugate ContDiff
open VacuumBellSeparation Complex MeasureTheory Filter Topology

namespace N16

/-- Uniformly dominated pointwise convergence of functions of `k`, `θ`. -/
structure Lim (a : ℕ → ℝ × ℝ → ℝ → ℂ) (l : ℝ × ℝ → ℝ → ℂ) : Prop where
  meas : ∀ n, StronglyMeasurable (Function.uncurry (a n))
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n k θ, ‖a n k θ‖ ≤ C / (1 + θ ^ 2)
  lim : ∀ k θ, Tendsto (fun n => a n k θ) atTop (𝓝 (l k θ))

lemma tendsto_scale : Tendsto scale atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

lemma tendsto_div_scale (t : ℝ) : Tendsto (fun n => t / scale n) atTop (𝓝 0) :=
  tendsto_scale.const_div_atTop t

lemma tendsto_scale_sinh (ν t : ℝ) :
    Tendsto (fun n => scale n * (ν * Real.sinh (t / scale n))) atTop (𝓝 (ν * t)) := by
  have hd : HasDerivAt (fun x : ℝ => ν * Real.sinh (t * x)) (ν * t) 0 := by
    have := ((Real.hasDerivAt_sinh (t * 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_mul t)).const_mul ν
    simpa using this
  have h1 : Tendsto (fun n => (scale n)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_scale,
      Eventually.of_forall fun n => inv_ne_zero (scale_pos n).ne'⟩
  have := hd.tendsto_slope_zero.comp h1
  refine this.congr fun n => ?_
  simp [div_eq_mul_inv]

/-- Decay of the composed profile. -/
lemma eta0_sinh_decay {m : ℝ} (hm : 0 < m) : ∃ C : ℝ, 0 < C ∧ ∀ (Y ν u : ℝ), 0 < Y → m ≤ |ν| →
    ‖lap eta0 ((Y * (ν * Real.sinh u) : ℝ) : ℂ)‖ ≤ C / (1 + (m * (Y * u)) ^ 2) ^ 2 := by
  obtain ⟨C, hC, h⟩ := lap_decay eta0.contDiff eta0.hasCompactSupport
  refine ⟨C, hC, fun Y ν u hY hν => (h _).trans ?_⟩
  have := sq_le_sq_sinh (u := u) hm hν hY
  gcongr

/-- The wave integral after stripping the phase. -/
noncomputable def core (m b σ : ℝ) (c : ℕ → ℝ → ℝ) (f : ℝ → ℂ) (n : ℕ) (k : ℝ × ℝ) (θ : ℝ) : ℂ :=
  ∫ t : ℝ, (c n (θ - t / scale n) : ℂ) * f (θ - t / scale n) * cexp (-(I * ((b * m * t : ℝ) : ℂ)))
    * lap eta0 ((scale n * (σ * mu m k * Real.sinh (t / scale n)) : ℝ) : ℂ)

lemma core_eq (m b σ : ℝ) (c : ℕ → ℝ → ℝ) (f : ℝ → ℂ) (n : ℕ) (k : ℝ × ℝ) (θ : ℝ) :
    ∫ s : ℝ, (c n s : ℂ) * f s * cexp (I * ((b * (m * scale n) * s : ℝ) : ℂ))
        * lap (etaY (scale n)) ((σ * mu m k * Real.sinh (θ - s) : ℝ) : ℂ)
      = cexp (I * ((b * (m * scale n) * θ : ℝ) : ℂ)) * core m b σ c f n k θ := by
  rw [wave_subst (scale_pos n)
      (fun s => (c n s : ℂ) * f s * cexp (I * ((b * (m * scale n) * s : ℝ) : ℂ))),
    core, ← integral_const_mul]
  congr 1; ext t
  have hY : (scale n : ℂ) ≠ 0 := by exact_mod_cast (scale_pos n).ne'
  have : cexp (I * ((b * (m * scale n) * (θ - t / scale n) : ℝ) : ℂ))
      = cexp (I * ((b * (m * scale n) * θ : ℝ) : ℂ)) * cexp (-(I * ((b * m * t : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring
  rw [this]; ring

lemma sigma_mu {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (m : ℝ) (k : ℝ × ℝ) : m ≤ |σ * mu m k| := by
  have : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> simp
  rw [abs_mul, this, one_mul]
  exact (mu_ge m k).trans (le_abs_self _)

lemma sq_bound {m : ℝ} (hm : 0 < m) (x : ℝ) : 1 + x ^ 2 ≤ (1 + 1 / m ^ 2) * (1 + (m * x) ^ 2) := by
  have : (1 + 1 / m ^ 2) * (1 + (m * x) ^ 2) = 1 + x ^ 2 + (1 / m ^ 2 + (m * x) ^ 2) := by
    field_simp; ring
  rw [this]
  have : 0 ≤ 1 / m ^ 2 + (m * x) ^ 2 := by positivity
  linarith

lemma core_integrand_bound {m : ℝ} (hm : 0 < m) {Cf : ℝ} {f : ℝ → ℂ} (hCf : 0 ≤ Cf)
    (hf1 : ∀ s, ‖f s‖ ≤ Cf / (1 + s ^ 2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (Y ν θ t c b : ℝ), 1 ≤ Y → m ≤ |ν| → |c| ≤ 1 →
      ‖(c : ℂ) * f (θ - t / Y) * cexp (-(I * ((b * m * t : ℝ) : ℂ)))
        * lap eta0 ((Y * (ν * Real.sinh (t / Y)) : ℝ) : ℂ)‖
        ≤ D / (1 + θ ^ 2) * (1 + (m * t) ^ 2)⁻¹ := by
  obtain ⟨Ch, hCh, hh⟩ := eta0_sinh_decay hm
  refine ⟨2 * Cf * Ch * (1 + 1 / m ^ 2), by positivity, fun Y ν θ t c b hY hν hc => ?_⟩
  have hY0 : 0 < Y := by linarith
  have e1 : ‖cexp (-(I * ((b * m * t : ℝ) : ℂ)))‖ = 1 := by
    rw [show -(I * ((b * m * t : ℝ) : ℂ)) = ((-(b * m * t) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have h3 := hh Y ν (t / Y) hY0 hν
  rw [mul_div_cancel₀ t hY0.ne'] at h3
  have h2 := (hf1 (θ - t / Y))
  have h4 : (t / Y) ^ 2 ≤ t ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) (by nlinarith : 0 ≤ Y ^ 2 - 1)]
  have h5 : Cf / (1 + (θ - t / Y) ^ 2) ≤ Cf *
      (2 * ((1 + 1 / m ^ 2) * (1 + (m * t) ^ 2)) / (1 + θ ^ 2)) := by
    rw [← mul_one_div]
    refine mul_le_mul_of_nonneg_left ((peetre θ (t / Y)).trans ?_) hCf
    have := sq_bound hm t
    gcongr
    linarith
  rw [norm_mul, norm_mul, norm_mul, e1, mul_one, norm_real, Real.norm_eq_abs]
  calc |c| * ‖f (θ - t / Y)‖ * _ ≤ 1 *
      (Cf * (2 * ((1 + 1 / m ^ 2) * (1 + (m * t) ^ 2)) / (1 + θ ^ 2)))
        * (Ch / (1 + (m * t) ^ 2) ^ 2) := by
        refine mul_le_mul (mul_le_mul hc (h2.trans h5) (norm_nonneg _) zero_le_one) h3
            (norm_nonneg _) ?_
        positivity
    _ = _ := by field_simp

lemma core_lim {m : ℝ} (hm : 0 < m) (b : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {c : ℕ → ℝ → ℝ}
    (hc : ∀ n, Continuous (c n)) (hc1 : ∀ n s, |c n s| ≤ 1)
    (hc2 : ∀ (x : ℕ → ℝ) (x0 : ℝ), Tendsto x atTop (𝓝 x0) →
        Tendsto (fun n => c n (x n)) atTop (𝓝 1))
    {f : ℝ → ℂ} (hf : Continuous f) (hf1 : ∃ C, 0 ≤ C ∧ ∀ s, ‖f s‖ ≤ C / (1 + s ^ 2)) :
    Lim (core m b σ c f) (fun k θ => f θ *
      ((2 * Real.pi / mu m k * eta0 (b * σ * (m / mu m k)) : ℝ) : ℂ)) := by
  obtain ⟨Cf, hCf, hf1⟩ := hf1
  obtain ⟨D, hD, hb⟩ := core_integrand_bound hm hCf hf1
  have hl := lap_continuous eta0.contDiff eta0.hasCompactSupport
  have hi : Integrable fun t : ℝ => (1 + (m * t) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_mul_left' hm.ne'
  have cont : ∀ n, Continuous fun x : ((ℝ × ℝ) × ℝ) × ℝ =>
      (c n (x.1.2 - x.2 / scale n) : ℂ) * f (x.1.2 - x.2 / scale n) *
        cexp (-(I * ((b * m * x.2 : ℝ) : ℂ))) *
        lap eta0 ((scale n * (σ * mu m x.1.1 * Real.sinh (x.2 / scale n)) : ℝ) : ℂ) := fun n => by
    have hmu := mu_continuous m
    have hs : Continuous fun x : ((ℝ × ℝ) × ℝ) × ℝ => x.1.2 - x.2 / scale n := by fun_prop
    refine ((((continuous_ofReal.comp ((hc n).comp hs)).mul (hf.comp hs)).mul (by fun_prop))).mul
      (hl.comp ?_)
    have : Continuous fun x : ((ℝ × ℝ) × ℝ) × ℝ => mu m x.1.1 := hmu.comp (by fun_prop)
    have h2 : Continuous fun x : ((ℝ × ℝ) × ℝ) × ℝ => Real.sinh (x.2 / scale n) :=
      Real.continuous_sinh.comp (by fun_prop)
    exact continuous_const.mul ((continuous_const.mul this).mul h2)
  refine ⟨fun n => ?_, ⟨D * ∫ t, (1 + (m * t) ^ 2)⁻¹, ?_, fun n k θ => ?_⟩, fun k θ => ?_⟩
  · exact (cont n).stronglyMeasurable.integral_prod_right'
  · exact mul_nonneg hD (integral_nonneg fun t => by positivity)
  · refine (norm_integral_le_of_norm_le (hi.const_mul (D / (1 + θ ^ 2)))
      (Eventually.of_forall fun t =>
          hb _ _ θ t _ b (one_le_scale n) (sigma_mu hσ m k) (hc1 n _))).trans
      (le_of_eq ?_)
    rw [integral_const_mul]; ring
  · have hμ : 0 < mu m k := hm.trans_le (mu_ge m k)
    rw [← lap_eta0_transform hμ m hσ, ← integral_const_mul]
    refine tendsto_integral_of_dominated_convergence
        (fun t => D / (1 + θ ^ 2) * (1 + (m * t) ^ 2)⁻¹)
      (fun n => ?_) (hi.const_mul _) (fun n => Eventually.of_forall fun t =>
        hb _ _ θ t _ b (one_le_scale n) (sigma_mu hσ m k) (hc1 n _))
            (Eventually.of_forall fun t => ?_)
    · exact ((cont n).comp (Continuous.prodMk_right (k, θ))).aestronglyMeasurable
    · have hs : Tendsto (fun n => θ - t / scale n) atTop (𝓝 θ) := by
        simpa using (tendsto_div_scale t).const_sub θ
      have h1 := (continuous_ofReal.tendsto _).comp (hc2 _ _ hs)
      have h2 := (hf.tendsto θ).comp hs
      have h3 := (hl.tendsto _).comp (tendsto_scale_sinh (σ * mu m k) t)
      have := ((h1.mul h2).mul_const (cexp (-(I * ((b * m * t : ℝ) : ℂ))))).mul h3
      simp only [ofReal_one, one_mul, Function.comp_def, ← mul_assoc] at this ⊢
      exact this

lemma Lim.mul_unimod {a : ℕ → ℝ × ℝ → ℝ → ℂ} {l : ℝ × ℝ → ℝ → ℂ} (h : Lim a l)
    {e : ℝ × ℝ → ℝ → ℂ} (he : Continuous (Function.uncurry e)) (he1 : ∀ k θ, ‖e k θ‖ = 1) :
    Lim (fun n k θ => e k θ * a n k θ) (fun k θ => e k θ * l k θ) where
  meas n := he.stronglyMeasurable.mul (h.meas n)
  bound := by
    obtain ⟨C, hC, hb⟩ := h.bound
    exact ⟨C, hC, fun n k θ => by rw [norm_mul, he1, one_mul]; exact hb n k θ⟩
  lim k θ := (h.lim k θ).const_mul _

lemma Lim.perturb {a r : ℕ → ℝ × ℝ → ℝ → ℂ} {l : ℝ × ℝ → ℝ → ℂ} (h : Lim a l)
    (hr : ∀ n, StronglyMeasurable (Function.uncurry (r n))) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hd : ∀ n k θ, ‖r n k θ - a n k θ‖ ≤ δ n / (1 + θ ^ 2)) : Lim r l where
  meas := hr
  bound := by
    obtain ⟨C, hC, hb⟩ := h.bound
    obtain ⟨D, hD⟩ := hδ.bddAbove_range
    have hD' : ∀ n, δ n ≤ D := fun n => hD ⟨n, rfl⟩
    refine ⟨C + |D|, by positivity, fun n k θ => ?_⟩
    have h1 : ‖r n k θ‖ ≤ ‖a n k θ‖ + ‖r n k θ - a n k θ‖ := norm_le_insert' _ _
    have h2 : δ n / (1 + θ ^ 2) ≤ |D| / (1 + θ ^ 2) := by
      have := (hD' n).trans (le_abs_self D)
      gcongr
    rw [add_div]
    linarith [hb n k θ, hd n k θ]
  lim k θ := by
    have h1 : Tendsto (fun n => r n k θ - a n k θ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => hd n k θ) ?_
      simpa using hδ.div_const (1 + θ ^ 2)
    simpa using h1.add (h.lim k θ)

/-- Dominated convergence for the iterated integrals. -/
lemma Lim.inner {a a' : ℕ → ℝ × ℝ → ℝ → ℂ} {l l' : ℝ × ℝ → ℝ → ℂ} (h : Lim a l) (h' : Lim a' l')
    {Z : ℝ × ℝ → ℂ} (hZ : Integrable Z) :
    Tendsto (fun n => ∫ k, Z k * ∫ θ, conj (a n k θ) * a' n k θ) atTop
      (𝓝 (∫ k, Z k * ∫ θ, conj (l k θ) * l' k θ)) := by
  obtain ⟨C, hC, hb⟩ := h.bound
  obtain ⟨C', hC', hb'⟩ := h'.bound
  have mm : ∀ n, StronglyMeasurable fun x : (ℝ × ℝ) × ℝ => conj (a n x.1 x.2) * a' n x.1 x.2 :=
      fun n =>
    (continuous_conj.comp_stronglyMeasurable (h.meas n)).mul (h'.meas n)
  have hbd : ∀ n k θ, ‖conj (a n k θ) * a' n k θ‖ ≤ C * C' * (1 + θ ^ 2)⁻¹ := fun n k θ => by
    rw [norm_mul, RCLike.norm_conj]
    refine (mul_le_mul (hb n k θ) (hb' n k θ) (norm_nonneg _) (by positivity)).trans ?_
    rw [div_mul_div_comm, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by positivity)
    nlinarith [sq_nonneg θ]
  have hi := integrable_inv_one_add_sq.const_mul (C * C')
  refine tendsto_integral_of_dominated_convergence
    (fun k => ‖Z k‖ * ∫ θ : ℝ, C * C' * (1 + θ ^ 2)⁻¹) (fun n => ?_) (hZ.norm.mul_const _)
    (fun n => Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k => ?_)
  · exact hZ.aestronglyMeasurable.mul (mm n).integral_prod_right'.aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hi
      (Eventually.of_forall fun θ => hbd n k θ)) (norm_nonneg _)
  · refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence _ (fun n => ?_) hi
      (fun n => Eventually.of_forall fun θ => hbd n k θ) (Eventually.of_forall fun θ => ?_))
    · exact ((mm n).comp_measurable measurable_prodMk_left).aestronglyMeasurable
    · exact ((continuous_conj.tendsto _).comp (h.lim k θ)).mul (h'.lim k θ)

/-- The error of cutting the Gaussian at `|s| ≈ Y` is small relative to `ε`. -/
lemma tail_tendsto (m : ℝ) {b : ℝ} (hb : 0 < b) (M : ℝ) :
    Tendsto (fun n => (small m n)⁻¹ * (scale n * Real.exp (-b * scale n ^ 2)) * M) atTop (𝓝 0) := by
  have h1 : Tendsto (fun Y : ℝ => Y * ((Real.pi * m + 1) - b * Y)) atTop atBot := by
    refine tendsto_id.atTop_mul_atBot₀ ?_
    exact tendsto_atBot_add_const_left _ _
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hb))
  have h2 := Real.tendsto_exp_atBot.comp (h1.comp tendsto_scale)
  have h3 : Tendsto (fun n => (small m n)⁻¹ * (scale n * Real.exp (-b * scale n ^ 2))) atTop
      (𝓝 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_) h2
    · have := (scale_pos n).le; unfold small; positivity
    · have e : scale n ≤ Real.exp (scale n) := by linarith [Real.add_one_le_exp (scale n)]
      calc (small m n)⁻¹ * (scale n * Real.exp (-b * scale n ^ 2))
          ≤ (small m n)⁻¹ * (Real.exp (scale n) * Real.exp (-b * scale n ^ 2)) := by
            unfold small; gcongr
        _ = _ := by
            unfold small
            rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
            simp only [Function.comp_apply]
            congr 1; ring
  simpa using h3.mul_const M

lemma cut_abs_sub_one (x : ℝ) : |cut x - 1| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [cut.nonneg (x := x), cut.le_one (x := x)]

lemma cut_eq_one {x : ℝ} (h : |x| ≤ 1) : cut x = 1 :=
  cut.one_of_mem_closedBall (by simpa [cut, Real.dist_eq] using h)

lemma integrable_poly_gauss {b : ℝ} (hb : 0 < b) :
    Integrable fun s : ℝ => (1 + s ^ 2) * Real.exp (-b * s ^ 2) := by
  have h1 := integrable_exp_neg_mul_sq hb
  have h2 := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  refine (h1.add h2).congr (Eventually.of_forall fun s => ?_)
  simp only [Pi.add_apply, Real.rpow_two]; ring

lemma cut_gauss {Y : ℝ} (hY : 0 < Y) (b s : ℝ) (hb : 0 < b) :
    |cut (s / Y) - 1| * Real.exp (-(2 * b) * s ^ 2) ≤ Real.exp (-b * Y ^ 2) *
        Real.exp (-b * s ^ 2) := by
  rcases le_total (|s / Y|) 1 with h | h
  · rw [cut_eq_one h, sub_self, abs_zero, zero_mul]; positivity
  · have : Y ^ 2 ≤ s ^ 2 := by
      rw [abs_div, abs_of_pos hY, le_div_iff₀ hY, one_mul] at h
      rw [← sq_abs s]; exact pow_le_pow_left₀ hY.le h 2
    refine (mul_le_of_le_one_left (Real.exp_pos _).le (cut_abs_sub_one _)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith

lemma cut_error {m b D : ℝ} (hm : 0 < m) (hb : 0 < b) (hD : 0 ≤ D) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ (n : ℕ) (ν θ : ℝ) (F : ℝ → ℂ), m ≤ |ν| → Continuous F →
      (∀ s, ‖F s‖ ≤ D * Real.exp (-(2 * b) * s ^ 2)) →
      ‖(∫ s : ℝ, (cut (s / scale n) : ℂ) * F s *
          lap (etaY (scale n)) ((ν * Real.sinh (θ - s) : ℝ) : ℂ))
        - ∫ s : ℝ, F s * lap (etaY (scale n)) ((ν * Real.sinh (θ - s) : ℝ) : ℂ)‖
        ≤ small m n * (δ n / (1 + θ ^ 2)) := by
  obtain ⟨Ch, hCh, hh⟩ := eta0_sinh_decay hm
  have hJ := integrable_poly_gauss hb
  refine ⟨_, tail_tendsto m hb
      (2 * D * Ch * (1 + 1 / m ^ 2) * ∫ s : ℝ, (1 + s ^ 2) * Real.exp (-b * s ^ 2)),
    fun n ν θ F hν hF hF1 => ?_⟩
  have hY := scale_pos n
  have hY1 := one_le_scale n
  have hl : Continuous fun s => lap (etaY (scale n)) ((ν * Real.sinh (θ - s) : ℝ) : ℂ) :=
    (lap_continuous (contDiff_etaY _) (hasCompactSupport_etaY hY)).comp
      (continuous_const.mul (Real.continuous_sinh.comp (by fun_prop)))
  have hlb : ∀ s, ‖lap (etaY (scale n)) ((ν * Real.sinh (θ - s) : ℝ) : ℂ)‖
      ≤ scale n * (Ch * ((1 + 1 / m ^ 2) * (2 * (1 + s ^ 2) / (1 + θ ^ 2)))) := fun s => by
    rw [lap_etaY hY, norm_mul, norm_real, Real.norm_of_nonneg hY.le]
    refine mul_le_mul_of_nonneg_left ((hh _ ν (θ - s) hY hν).trans ?_) hY.le
    rw [← mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ hCh.le
    have p := peetre θ s
    have q := sq_bound hm (θ - s)
    have r : (m * (θ - s)) ^ 2 ≤ (m * (scale n * (θ - s))) ^ 2 := by
      rw [show m * (scale n * (θ - s)) = scale n * (m * (θ - s)) by ring, mul_pow (scale n)]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hY1)
    calc 1 / (1 + (m * (scale n * (θ - s))) ^ 2) ^ 2 ≤ 1 / (1 + (m * (θ - s)) ^ 2) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          nlinarith [sq_nonneg (m * (scale n * (θ - s)))]
      _ ≤ (1 + 1 / m ^ 2) * (1 / (1 + (θ - s) ^ 2)) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
      _ ≤ _ := by gcongr
  have hc : Continuous fun s : ℝ => (cut (s / scale n) : ℂ) :=
    continuous_ofReal.comp (cut.continuous.comp (by fun_prop))
  -- the pointwise bound of the difference
  have hdiff : ∀ s, ‖((cut (s / scale n) : ℂ) - 1) * F s *
      lap (etaY (scale n)) ((ν * Real.sinh (θ - s) : ℝ) : ℂ)‖
      ≤ (scale n * Real.exp (-b * scale n ^ 2)) * (2 * D * Ch * (1 + 1 / m ^ 2)) / (1 + θ ^ 2) *
        ((1 + s ^ 2) * Real.exp (-b * s ^ 2)) := fun s => by
    rw [norm_mul, norm_mul, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    have g := cut_gauss hY b s hb
    calc |cut (s / scale n) - 1| * ‖F s‖ * ‖lap (etaY (scale n)) ((ν * Real.sinh (θ - s) : ℝ) : ℂ)‖
        ≤ |cut (s / scale n) - 1| * (D * Real.exp (-(2 * b) * s ^ 2)) *
          (scale n * (Ch * ((1 + 1 / m ^ 2) * (2 * (1 + s ^ 2) / (1 + θ ^ 2))))) := by
          have := hF1 s
          have := hlb s
          gcongr
      _ = (|cut (s / scale n) - 1| * Real.exp (-(2 * b) * s ^ 2)) * (D *
          (scale n * (Ch * ((1 + 1 / m ^ 2) * (2 * (1 + s ^ 2) / (1 + θ ^ 2)))))) := by ring
      _ ≤ (Real.exp (-b * scale n ^ 2) * Real.exp (-b * s ^ 2)) * (D *
          (scale n * (Ch * ((1 + 1 / m ^ 2) * (2 * (1 + s ^ 2) / (1 + θ ^ 2)))))) :=
          mul_le_mul_of_nonneg_right g (by positivity)
      _ = _ := by ring
  have i1 : Integrable fun s => ((cut (s / scale n) : ℂ) - 1) * F s *
      lap (etaY (scale n)) ((ν * Real.sinh (θ - s) : ℝ) : ℂ) :=
    (hJ.const_mul _).mono' (((hc.sub continuous_const).mul hF).mul hl).aestronglyMeasurable
      (Eventually.of_forall hdiff)
  have i2 : Integrable fun s => F s * lap (etaY (scale n)) ((ν * Real.sinh (θ - s) : ℝ) : ℂ) := by
    refine ((integrable_poly_gauss (b := 2 * b) (by positivity)).const_mul
      (D * (scale n * (Ch * ((1 + 1 / m ^ 2) * (2 / (1 + θ ^ 2))))))).mono'
      (hF.mul hl).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    rw [norm_mul]
    refine (mul_le_mul (hF1 s) (hlb s) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  have e : (∫ s : ℝ, (cut (s / scale n) : ℂ) * F s *
      lap (etaY (scale n)) ((ν * Real.sinh (θ - s) : ℝ) : ℂ))
        - ∫ s : ℝ, F s * lap (etaY (scale n)) ((ν * Real.sinh (θ - s) : ℝ) : ℂ)
      = ∫ s : ℝ, ((cut (s / scale n) : ℂ) - 1) * F s *
        lap (etaY (scale n)) ((ν * Real.sinh (θ - s) : ℝ) : ℂ) := by
    rw [sub_eq_iff_eq_add, ← integral_add i1 i2]
    congr 1; ext s; ring
  rw [e]
  refine (norm_integral_le_of_norm_le (hJ.const_mul _) (Eventually.of_forall hdiff)).trans
      (le_of_eq ?_)
  have hs : small m n ≠ 0 := (Real.exp_pos _).ne'
  rw [integral_const_mul]
  field_simp

end N16
