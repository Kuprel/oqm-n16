import N16.Violation.PacketWaves
import N16.Violation.PacketIdentities

/-!
# The limits of the inner products of the packets

`packets_asymptotics`: after dividing by the appropriate powers of `ε = exp(-π m Y)` the inner
products of the packets `A`, `B`, `C̄` and their conjugates converge,
    and the width `τ` can be chosen
so that the overlap of `A.bar` and `B` is close to its Cauchy-Schwarz bound.

Paper: Section 5.
-/

open scoped ComplexConjugate ContDiff
open VacuumBellSeparation Complex MeasureTheory Filter Topology

namespace N16

/-- The limiting amplitude of a Gaussian packet with edge `e` and shift `c`. -/
noncomputable def limA (m τ e c x : ℝ) (k : ℝ × ℝ) (θ : ℝ) : ℂ :=
  edge m e k θ * (gss τ (θ + I * c) * (limM m x k : ℂ))

lemma fam_direct {m τ : ℝ} (hm : 0 < m)
    (hτ : 0 < τ) {P : ℕ → Packet} {σ b c e x : ℝ} {ζ : ℝ × ℝ → ℂ}
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hσ : σ = 1 ∨ σ = -1) (hx : b * σ = x)
    (hσP : ∀ n, (P n).σ = σ) (hG : ∀ n s, (P n).G s = gpack τ c (b * (m * scale n)) (L n) s)
    (hη : ∀ n, (P n).η = etaY (scale n)) (he : ∀ n, (P n).e = e) (hζ : ∀ n, (P n).ζ = ζ) :
    Fam m P (zhat ζ) (fun _ => 1) b (limA m τ e c x) := by
  subst hx
  refine Fam.of_wave hζ he (cut_core_lim hm hτ b hσ c hL) fun n k θ => ?_
  unfold Packet.wave
  simp only [hG, hη, hσP]
  rw [gwave_eq, ofReal_one, one_mul]

lemma fam_shifted {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) {P : ℕ → Packet} {σ σ' b c c' e x : ℝ}
    {ζ : ℝ × ℝ → ℂ} (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1) (hx : b * σ' = x)
    (hσP : ∀ n, (P n).σ = σ) (hG : ∀ n s, (P n).G s = gpack τ c (b * (m * scale n)) (scale n) s)
    (hη : ∀ n, (P n).η = etaY (scale n)) (he : ∀ n, (P n).e = e) (hζ : ∀ n, (P n).ζ = ζ)
    (hs : ∀ n k θ, ∫ s : ℝ, gss τ (s + I * c) * cexp (I * ((b * (m * scale n) * s : ℝ) : ℂ))
        * lap (etaY (scale n)) ((σ * mu m k * Real.sinh (θ - s) : ℝ) : ℂ)
      = (small m n : ℂ) * ∫ s : ℝ, gss τ (s + I * c') * cexp (I * ((b * (m * scale n) * s : ℝ) : ℂ))
        * lap (etaY (scale n)) ((σ' * mu m k * Real.sinh (θ - s) : ℝ) : ℂ)) :
    Fam m P (zhat ζ) (small m) b (limA m τ e c' x) := by
  subst hx
  obtain ⟨r, hr, hw⟩ := shifted_lim hm hτ b hσ hσ' c c' hs
  refine Fam.of_wave hζ he hr fun n k θ => ?_
  unfold Packet.wave
  simp only [hG, hη, hσP]
  exact hw n k θ

lemma tendsto_slowLen : Tendsto slowLen atTop atTop := by
  unfold slowLen
  exact (tendsto_atTop_add_const_left _ _
      (Real.tendsto_log_atTop.comp tendsto_scale)).atTop_div_const
    (by norm_num)

section families
variable {m d τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
include hm hτ

lemma fam_Abar : Fam m (fun n => (packA m τ n).bar) (zhat fun z => conj (zeta0 z)) (fun _ => 1) (-1)
    (limA m τ 0 0 1) :=
  fam_direct (σ := -1) hm hτ tendsto_scale (Or.inr rfl) (by norm_num) (fun _ => rfl)
    (fun n s => by
      show conj (gpack τ 0 (m * scale n) (scale n) s) = _
      rw [conj_gpack, neg_zero, neg_one_mul]) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

lemma fam_Bbar : Fam m (fun n => (packB m d τ n).bar) (zhat zeta0) (fun _ => 1) 1
    (limA m τ d (-Real.pi) 1) :=
  fam_direct (σ := 1) hm hτ tendsto_scale (Or.inl rfl) (by norm_num) (fun _ => rfl)
    (fun n s => by
      show conj (gpack τ Real.pi (-(m * scale n)) (scale n) s) = _
      rw [conj_gpack, neg_neg, one_mul]) (fun _ => rfl) (fun _ => rfl)
    (fun _ => funext fun z => conj_conj (zeta0 z))

lemma fam_C : Fam m (packC m τ) (zhat zeta0) (fun _ => 1) 1 (limA m τ 0 Real.pi 1) :=
  fam_direct (σ := 1) hm hτ tendsto_slowLen (Or.inl rfl) (by norm_num) (fun _ => rfl)
    (fun n s => by
      show gpack τ Real.pi (m * scale n) (slowLen n) s = _
      rw [one_mul]) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

lemma fam_Cbar : Fam m (fun n => (packC m τ n).bar) (zhat fun z => conj (zeta0 z)) (fun _ => 1) (-1)
    (limA m τ 0 (-Real.pi) (-1)) :=
  fam_direct (σ := 1) hm hτ tendsto_slowLen (Or.inl rfl) (by norm_num) (fun _ => rfl)
    (fun n s => by
      show conj (gpack τ Real.pi (m * scale n) (slowLen n) s) = _
      rw [conj_gpack, neg_one_mul]) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

lemma fam_A : Fam m (packA m τ) (zhat zeta0) (small m) 1 (limA m τ 0 Real.pi 1) :=
  fam_shifted (σ := -1) (σ' := 1) (c := 0) hm hτ (Or.inr rfl) (Or.inl rfl) (by norm_num)
      (fun _ => rfl)
    (fun n s => by
      show gpack τ 0 (m * scale n) (scale n) s = _
      rw [one_mul]) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun n k θ => by
      have := shift1 hτ (contDiff_etaY (scale n)).continuous (hasCompactSupport_etaY (scale_pos n))
        (etaY_pos_supp (scale_pos n)) (hm.trans_le (mu_ge m k)) (m * scale n) θ
      simpa only [ofReal_zero, mul_zero, add_zero, one_mul, small] using this)

lemma fam_B : Fam m (packB m d τ) (zhat fun z => conj (zeta0 z)) (small m) (-1) (limA m τ d 0 1) :=
  fam_shifted (σ := 1) (σ' := -1) (c := Real.pi) hm hτ (Or.inl rfl) (Or.inr rfl) (by norm_num)
    (fun _ => rfl)
    (fun n s => by
      show gpack τ Real.pi (-(m * scale n)) (scale n) s = _
      rw [neg_one_mul]) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun n k θ => by
      have := shift2 hτ (contDiff_etaY (scale n)).continuous (hasCompactSupport_etaY (scale_pos n))
        (etaY_pos_supp (scale_pos n)) (hm.trans_le (mu_ge m k)) (m * scale n) θ
      simpa only [ofReal_zero, mul_zero, add_zero, one_mul, neg_one_mul, small] using this)

end families

/-- The `θ`-integral of the product of two limiting amplitudes. -/
lemma limA_inner (m τ e e' c : ℝ) (k : ℝ × ℝ) (θ : ℝ) :
    conj (limA m τ e c 1 k θ) * limA m τ e' c 1 k θ =
      ((Real.exp (c ^ 2 / τ ^ 2) * limM m 1 k ^ 2 : ℝ) : ℂ) *
        ((Real.exp (-(θ ^ 2 / τ ^ 2)) : ℂ) *
            cexp (I * (((e' - e) * mu m k * Real.sinh θ : ℝ) : ℂ))) := by
  have h := conj_gss_mul τ θ c
  have h2 : conj (edge m e k θ) * edge m e' k θ
      = cexp (I * (((e' - e) * mu m k * Real.sinh θ : ℝ) : ℂ)) := by
    unfold edge
    rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, conj_I, conj_ofReal]
    congr 1; push_cast; ring
  rw [← h2]
  unfold limA
  simp only [map_mul, conj_ofReal]
  rw [show conj (edge m e k θ) * (conj (gss τ (θ + I * c)) * (limM m 1 k : ℂ)) *
      (edge m e' k θ * (gss τ (θ + I * c) * (limM m 1 k : ℂ))) =
      (conj (gss τ (θ + I * c)) * gss τ (θ + I * c)) * (limM m 1 k : ℂ) ^ 2 *
        (conj (edge m e k θ) * edge m e' k θ) by ring, h]
  push_cast; ring

lemma diag_value (m τ e c : ℝ) {Z : ℝ × ℝ → ℂ} (hZ : ∫ k, ‖Z k‖ ^ 2 * limM m 1 k ^ 2 = I0 m) :
    ∫ k, conj (Z k) * Z k * ∫ θ, conj (limA m τ e c 1 k θ) * limA m τ e c 1 k θ
      = ((I0 m * G0 τ * Real.exp (c ^ 2 / τ ^ 2) : ℝ) : ℂ) := by
  have e1 : ∀ k, ∫ θ, conj (limA m τ e c 1 k θ) * limA m τ e c 1 k θ
      = ((Real.exp (c ^ 2 / τ ^ 2) * limM m 1 k ^ 2 * G0 τ : ℝ) : ℂ) := fun k => by
    simp only [limA_inner, sub_self, zero_mul, ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [integral_const_mul, integral_complex_ofReal, ← ofReal_mul]; rfl
  simp only [e1]
  rw [← hZ, ← integral_mul_const, ← integral_mul_const, ← integral_complex_ofReal]
  congr 1; ext k
  rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, ← ofReal_mul]
  congr 1; ring

/-- The off-diagonal limit is close to the diagonal one. -/
lemma theta_close {m d τ : ℝ} (hm : 0 < m) (hd : 0 < d) (hτ : 0 < τ) (h1 : τ ≤ 1)
    (h2 : d * (2 * m) * (2 * Real.exp 2 * τ) ≤ 1 / 10) {Z : ℝ × ℝ → ℂ}
    (hZi : Integrable fun k => ‖Z k‖ ^ 2 * limM m 1 k ^ 2)
    (hZ : ∫ k, ‖Z k‖ ^ 2 * limM m 1 k ^ 2 = I0 m) :
    ‖(∫ k, conj (Z k) * Z k * ∫ θ, conj (limA m τ 0 0 1 k θ) * limA m τ d 0 1 k θ)
      - ((I0 m * G0 τ : ℝ) : ℂ)‖ ≤ 1 / 10 * (I0 m * G0 τ) := by
  set T : ℝ × ℝ → ℂ := fun k => ∫ θ : ℝ, (Real.exp (-(θ ^ 2 / τ ^ 2)) : ℂ) *
    cexp (I * ((d * mu m k * Real.sinh θ : ℝ) : ℂ)) with hT
  have hTm : StronglyMeasurable T := by
    have hc : Continuous fun x : (ℝ × ℝ) × ℝ => (Real.exp (-(x.2 ^ 2 / τ ^ 2)) : ℂ) *
        cexp (I * ((d * mu m x.1 * Real.sinh x.2 : ℝ) : ℂ)) := by
      have := continuous_edge m d
      exact (by fun_prop : Continuous fun x : (ℝ × ℝ) × ℝ =>
          (Real.exp (-(x.2 ^ 2 / τ ^ 2)) : ℂ)).mul this
    exact hc.stronglyMeasurable.integral_prod_right'
  have hTb : ∀ k, ‖T k‖ ≤ G0 τ := fun k => by
    refine norm_integral_le_of_norm_le (integrable_gauss hτ) (Eventually.of_forall fun θ => ?_)
    rw [norm_mul, mul_comm I, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have e1 : ∀ k, conj (Z k) * Z k * ∫ θ, conj (limA m τ 0 0 1 k θ) * limA m τ d 0 1 k θ
      = ((‖Z k‖ ^ 2 * limM m 1 k ^ 2 : ℝ) : ℂ) * T k := fun k => by
    simp only [limA_inner, sub_zero]
    rw [integral_const_mul, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq, hT]
    simp only [zero_pow two_ne_zero, zero_div, Real.exp_zero, one_mul]
    push_cast; ring
  have e2 : ((I0 m * G0 τ : ℝ) : ℂ) = ∫ k, ((‖Z k‖ ^ 2 * limM m 1 k ^ 2 : ℝ) : ℂ) * (G0 τ : ℂ) := by
    rw [integral_mul_const, integral_complex_ofReal, hZ, ofReal_mul]
  have j1 : Integrable fun k => ((‖Z k‖ ^ 2 * limM m 1 k ^ 2 : ℝ) : ℂ) * T k :=
    hZi.ofReal.mul_bdd (c := G0 τ) hTm.aestronglyMeasurable (Eventually.of_forall hTb)
  have j2 : Integrable fun k => ((‖Z k‖ ^ 2 * limM m 1 k ^ 2 : ℝ) : ℂ) * (G0 τ : ℂ) :=
    hZi.ofReal.mul_const _
  simp only [e1]
  rw [e2, ← integral_sub j1 j2]
  refine (norm_integral_le_of_norm_le (hZi.mul_const (1 / 10 * G0 τ))
    (Eventually.of_forall fun k => ?_)).trans (le_of_eq ?_)
  · rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    by_cases h0 : limM m 1 k = 0
    · simp [h0]
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hμ := mu_lt_of_limM hm h0
      have hμ0 : 0 < mu m k := hm.trans_le (mu_ge m k)
      refine (edge_gauss hτ h1 (a := d * mu m k) (A := d * (2 * m)) ?_).trans ?_
      · rw [abs_of_pos (by positivity)]; gcongr
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h2 (G0_pos hτ).le
  · rw [integral_mul_const, hZ]; ring

/-- The limits of the inner products of the three packet families. -/
theorem packets_asymptotics {m d : ℝ} (hm : 0 < m) (hd : 0 < d) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ (K Q : ℝ) (ϑ : ℂ), 0 < K ∧ 0 < Q ∧ 3 / 4 < ‖ϑ‖ ^ 2 ∧
      let ε : ℕ → ℂ := fun n => (small m n : ℂ)
      let A := packA m τ
      let B := packB m d τ
      let C' := packC m τ
      Tendsto (fun n => ampInner m (A n) (A n) / ε n ^ 2) atTop (𝓝 ((K * Q : ℝ) : ℂ)) ∧
      Tendsto (fun n => ampInner m (A n).bar (A n).bar) atTop (𝓝 ((K : ℝ) : ℂ)) ∧
      Tendsto (fun n => ampInner m (B n) (B n) / ε n ^ 2) atTop (𝓝 ((K : ℝ) : ℂ)) ∧
      Tendsto (fun n => ampInner m (B n).bar (B n).bar) atTop (𝓝 ((K * Q : ℝ) : ℂ)) ∧
      Tendsto (fun n => ampInner m (C' n).bar (C' n).bar) atTop (𝓝 0) ∧
      Tendsto (fun n => ampInner m (C' n) (C' n)) atTop (𝓝 ((K * Q : ℝ) : ℂ)) ∧
      Tendsto (fun n => ampInner m (A n).bar (B n) / ε n) atTop (𝓝 ((K : ℝ) * ϑ)) ∧
      Tendsto (fun n => ampInner m (C' n) (A n) / ε n) atTop (𝓝 ((K * Q : ℝ) : ℂ)) := by
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := exists_tau hm hd
  have hI := I0_pos hm
  have hG := G0_pos hτ
  have hsm : ∀ n, small m n ≠ 0 := fun n => (Real.exp_pos _).ne'
  have h1 : ∀ _ : ℕ, (1 : ℝ) ≠ 0 := fun _ => one_ne_zero
  -- the two transverse transforms
  have nZ : ∀ k, ‖zhat (fun z => conj (zeta0 z)) k‖ = ‖zhat zeta0 (-k)‖ := fun k => by
    rw [zhat_conj_zeta0, RCLike.norm_conj]
  have sq : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq]
  have i1 : Integrable fun k => conj (zhat zeta0 k) * zhat zeta0 k := by
    simp only [sq]; exact zhat_zeta0_sq_integrable.ofReal
  have i2 : Integrable fun k => conj (zhat (fun z => conj (zeta0 z)) k) *
      zhat (fun z => conj (zeta0 z)) k := by
    simp only [sq, nZ]; exact zhat_zeta0_sq_integrable.comp_neg.ofReal
  have v1 : ∫ k, ‖zhat zeta0 k‖ ^ 2 * limM m 1 k ^ 2 = I0 m := rfl
  have v2 : ∫ k, ‖zhat (fun z => conj (zeta0 z)) k‖ ^ 2 * limM m 1 k ^ 2 = I0 m := by
    simp only [nZ]; exact I0_reflect m
  have v2i : Integrable fun k => ‖zhat (fun z => conj (zeta0 z)) k‖ ^ 2 * limM m 1 k ^ 2 := by
    refine (I0_integrable hm).comp_neg.congr (Eventually.of_forall fun k => ?_)
    simp only [nZ, limM, mu_neg]
  have close := theta_close hm hd hτ hτ1 hτ2 v2i v2
  set X : ℂ := ∫ k, conj (zhat (fun z => conj (zeta0 z)) k) * zhat (fun z => conj (zeta0 z)) k *
    ∫ θ, conj (limA m τ 0 0 1 k θ) * limA m τ d 0 1 k θ with hX
  have hc0 : 0 < 1 / (2 * (2 * Real.pi) ^ 3) := by have := Real.pi_pos; positivity
  have hIG : 0 < I0 m * G0 τ := mul_pos hI hG
  have hIG' : ((I0 m * G0 τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hIG.ne'
  refine ⟨τ, hτ, 1 / (2 * (2 * Real.pi) ^ 3) * (I0 m * G0 τ), Real.exp (Real.pi ^ 2 / τ ^ 2),
    X / ((I0 m * G0 τ : ℝ) : ℂ), mul_pos hc0 hIG, Real.exp_pos _, ?_, ?_⟩
  · have hle : ‖X / ((I0 m * G0 τ : ℝ) : ℂ) - 1‖ ≤ 1 / 10 := by
      rw [div_sub_one hIG', norm_div, norm_real, Real.norm_of_nonneg hIG.le, div_le_iff₀ hIG]
      exact close
    have h3 : ‖(1 : ℂ)‖ - ‖X / ((I0 m * G0 τ : ℝ) : ℂ)‖ ≤ ‖(1 : ℂ) - X / ((I0 m * G0 τ : ℝ) : ℂ)‖ :=
      norm_sub_norm_le _ _
    rw [norm_one, norm_sub_rev] at h3
    nlinarith
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := (fam_A hm hτ).inner (fam_A hm hτ) hsm hsm i1
      rw [diag_value m τ 0 _ v1] at this
      refine (this.congr fun n => by rw [pow_two]).trans_eq ?_
      congr 1; push_cast; ring
    · have := (fam_Abar hm hτ).inner (fam_Abar hm hτ) h1 h1 i2
      rw [diag_value m τ 0 _ v2] at this
      refine (this.congr fun n => by simp).trans_eq ?_
      congr 1; simp
    · have := (fam_B (d := d) hm hτ).inner (fam_B (d := d) hm hτ) hsm hsm i2
      rw [diag_value m τ d _ v2] at this
      refine (this.congr fun n => by rw [pow_two]).trans_eq ?_
      congr 1; simp
    · have := (fam_Bbar (d := d) hm hτ).inner (fam_Bbar (d := d) hm hτ) h1 h1 i1
      rw [diag_value m τ d _ v1] at this
      refine (this.congr fun n => by simp).trans_eq ?_
      congr 1; rw [neg_sq]; push_cast; ring
    · have := (fam_Cbar hm hτ).inner (fam_Cbar hm hτ) h1 h1 i2
      refine (this.congr fun n => by simp).trans_eq ?_
      congr 1; simp [limA, limM_neg hm]
    · have := (fam_C hm hτ).inner (fam_C hm hτ) h1 h1 i1
      rw [diag_value m τ 0 _ v1] at this
      refine (this.congr fun n => by simp).trans_eq ?_
      congr 1; push_cast; ring
    · have := (fam_Abar hm hτ).inner (fam_B (d := d) hm hτ) h1 hsm i2
      rw [← hX] at this
      refine (this.congr fun n => by simp).trans_eq ?_
      congr 1; rw [ofReal_mul _ (I0 m * G0 τ), mul_assoc, mul_div_cancel₀ X hIG']
    · have := (fam_C hm hτ).inner (fam_A hm hτ) h1 hsm i1
      rw [diag_value m τ 0 _ v1] at this
      refine (this.congr fun n => by simp).trans_eq ?_
      congr 1; push_cast; ring

end N16
