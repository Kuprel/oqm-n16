import N16.Violation.RareExcitations
import N16.Violation.Modes
import N16.Violation.PacketSupport
import N16.Violation.PacketIdentities
import N16.Violation.PacketLimits

/-!
# Test functions with a CHSH value above two

`exists_good`: for a large scale `Y` the three packets have supports in the two wedges and satisfy
the hypotheses of `chsh_of_modes` with a value above two.

Paper: Section 6.
-/

open scoped ComplexConjugate InnerProductSpace
open VacuumBellSeparation Complex Filter Topology

namespace N16

/-- Three complex test functions whose modes have a CHSH value above two. Only inner products of
one-particle vectors enter. -/
def Good (m : ℝ) (Fa Fb Fc : CTest) : Prop :=
  ∃ (pa qa pb qb pc qc : ℝ) (Tb Tc : ℂ) (α β : ℝ),
    GaugeMode m Fa pa qa ∧ GaugeMode m Fb pb qb ∧ GaugeMode m Fc pc qc ∧
    ctInner m Fa.bar Fb = Tb ∧ ctInner m Fb.bar Fa = Tb ∧ ctInner m Fa Fb = 0 ∧
    ctInner m Fa.bar Fb.bar = 0 ∧
    ctInner m Fa.bar Fc = Tc ∧ ctInner m Fc.bar Fa = Tc ∧ ctInner m Fa Fc = 0 ∧
    ctInner m Fa.bar Fc.bar = 0 ∧
    ‖Tb / ((Real.sqrt ((qa - pa) * (qb - pb)) : ℝ) : ℂ)‖ ^ 2
      < (1 + pa / (qa - pa)) * (1 + pb / (qb - pb)) ∧
    ‖Tc / ((Real.sqrt ((qa - pa) * (qc - pc)) : ℝ) : ℂ)‖ ^ 2
      < (1 + pa / (qa - pa)) * (1 + pc / (qc - pc)) ∧
    0 < β ∧
    2 < chshForm (pa / (qa - pa)) (pb / (qb - pb)) (pc / (qc - pc))
      (Tb / ((Real.sqrt ((qa - pa) * (qb - pb)) : ℝ) : ℂ))
      (Tc / ((Real.sqrt ((qa - pa) * (qc - pc)) : ℝ) : ℂ)) α β

lemma CTest.bar_bar (F : CTest) : F.bar.bar = F := by
  refine Prod.ext rfl (Subtype.ext (funext fun x => ?_))
  simp [CTest.bar, rsmul_val]

lemma ctInner_self_real {m : ℝ} (hm : 0 < m) (F : CTest) :
    ctInner m F F = ((ctInner m F F).re : ℂ) := by
  obtain ⟨K, _, _, κ, ha, hs, hκ⟩ := oneParticle_map hm
  rw [ctInner_eq hκ]
  exact ((conj_eq_iff_re).mp (inner_conj_symm _ _)).symm

lemma small_pos (m : ℝ) (n : ℕ) : 0 < small m n := Real.exp_pos _

lemma tendsto_small {m : ℝ} (hm : 0 < m) : Tendsto (small m) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
  exact (tendsto_scale.const_mul_atTop hm).const_mul_atTop Real.pi_pos

lemma tsupport_gpack (τ c q : ℝ) {L : ℝ} (hL : 0 < L) :
    tsupport (gpack τ c q L) ⊆ Set.Icc (-(2 * L)) (2 * L) := by
  refine closure_minimal (fun s hs => ?_) isClosed_Icc
  by_contra h
  refine hs ?_
  have : cut (s / L) = 0 := by
    refine cut_eq_zero ?_
    rw [abs_div, abs_of_pos hL, le_div_iff₀ hL]
    by_contra h'
    exact h (abs_le.mp (not_le.mp h').le)
  simp [gpack, this]

lemma packB_support {m d τ : ℝ} (n : ℕ) :
    ∀ s ∈ tsupport (packB m d τ n).G, ∀ y ∈ tsupport (packB m d τ n).η,
      d < (packB m d τ n).e + y * Real.exp (-|s|) := fun s _ y hy => by
  have : 0 < y := (packB m d τ n).hη0 hy
  have := mul_pos this (Real.exp_pos (-|s|))
  change d < d + _
  linarith

lemma packC_support {m d τ : ℝ} : ∀ᶠ n in atTop,
    ∀ s ∈ tsupport (packC m τ n).bar.G, ∀ y ∈ tsupport (packC m τ n).bar.η,
      d < (packC m τ n).bar.e + y * Real.exp (-|s|) := by
  have hlim : Tendsto (fun n => Real.exp (Real.log (scale n) / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((Real.tendsto_log_atTop.comp tendsto_scale).atTop_div_const
      two_pos)
  filter_upwards [hlim.eventually_gt_atTop (2 * Real.exp (1 / 2) * d)] with n hn s hs y hy
  have hY := scale_pos n
  have hs' : s ∈ tsupport (packC m τ n).G := by
    refine closure_mono (fun t ht => ?_) hs
    simp only [Packet.bar, Function.mem_support, ne_eq, map_eq_zero] at ht ⊢
    exact ht
  have h1 := tsupport_gpack τ Real.pi (m * scale n) (slowLen_pos n) hs'
  have h2 : |s| ≤ (1 + Real.log (scale n)) / 2 := by
    refine (abs_le.mpr h1).trans (le_of_eq ?_); unfold slowLen; ring
  have h3 : scale n / 2 ≤ y := (tsupport_etaY hY hy).1
  have h4 : Real.exp (-((1 + Real.log (scale n)) / 2)) ≤ Real.exp (-|s|) :=
    Real.exp_le_exp.mpr (neg_le_neg h2)
  have h5 : scale n / 2 * Real.exp (-((1 + Real.log (scale n)) / 2))
      = Real.exp (Real.log (scale n) / 2) / (2 * Real.exp (1 / 2)) := by
    rw [eq_div_iff (by positivity)]
    have e : scale n = Real.exp (Real.log (scale n)) := (Real.exp_log hY).symm
    have e2 : scale n / 2 * Real.exp (-((1 + Real.log (scale n)) / 2)) * (2 * Real.exp (1 / 2))
        = scale n * (Real.exp (-((1 + Real.log (scale n)) / 2)) * Real.exp (1 / 2)) := by ring
    rw [e2, ← Real.exp_add]
    conv_lhs => rw [e]
    rw [Real.log_exp, ← Real.exp_add]
    congr 1; ring
  have h6 : d < scale n / 2 * Real.exp (-((1 + Real.log (scale n)) / 2)) := by
    rw [h5, lt_div_iff₀ (by positivity)]; linarith
  have h7 : scale n / 2 * Real.exp (-((1 + Real.log (scale n)) / 2)) ≤ y * Real.exp (-|s|) :=
    mul_le_mul h3 h4 (Real.exp_pos _).le ((half_pos hY).le.trans h3)
  change d < 0 + _
  linarith

lemma gaugeMode_of {m : ℝ} (hm : 0 < m) (F : CTest) (h0 : ctInner m F.bar F = 0)
    (hlt : (ctInner m F F).re < (ctInner m F.bar F.bar).re) :
    GaugeMode m F (ctInner m F F).re (ctInner m F.bar F.bar).re :=
  ⟨ctInner_self_real hm F, ctInner_self_real hm F.bar, h0, hlt⟩

lemma tendsto_re_div {z : ℕ → ℂ} {ε : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n => z n / (ε n : ℂ) ^ 2) atTop (𝓝 (c : ℂ))) :
    Tendsto (fun n => (z n).re / ε n ^ 2) atTop (𝓝 c) := by
  have := (continuous_re.tendsto _).comp h
  rw [ofReal_re] at this
  refine this.congr fun n => ?_
  simp only [Function.comp]
  rw [← ofReal_pow, div_ofReal_re]

/-- The limits of the normalised parameters of two modes. -/
lemma tendsto_corr {T : ℕ → ℂ} {ε C C' : ℕ → ℝ} {t : ℂ} {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hT : Tendsto (fun n => T n / (ε n : ℂ)) atTop (𝓝 t)) (hC : Tendsto C atTop (𝓝 c))
    (hC' : Tendsto C' atTop (𝓝 c')) :
    Tendsto (fun n => T n / ((Real.sqrt (C n * C' n) : ℝ) : ℂ) / (ε n : ℂ)) atTop
      (𝓝 (t / ((Real.sqrt (c * c') : ℝ) : ℂ))) := by
  have h1 : Tendsto (fun n => ((Real.sqrt (C n * C' n) : ℝ) : ℂ)) atTop
      (𝓝 ((Real.sqrt (c * c') : ℝ) : ℂ)) :=
    (continuous_ofReal.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp (hC.mul hC'))
  have h0 : ((Real.sqrt (c * c') : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hc hc')).ne'
  exact (hT.div h1 h0).congr fun n => div_right_comm _ _ _

/-- For all `m, d > 0` there are good test functions in the two wedges. -/
theorem exists_good {m d : ℝ} (hm : 0 < m) (hd : 0 < d) :
    ∃ Fa Fb Fc : CTest, Good m Fa Fb Fc ∧
      (tsupport Fa.1.1 ⊆ leftWedge ∧ tsupport Fa.2.1 ⊆ leftWedge) ∧
      (tsupport Fb.1.1 ⊆ rightWedge d ∧ tsupport Fb.2.1 ⊆ rightWedge d) ∧
      (tsupport Fc.1.1 ⊆ rightWedge d ∧ tsupport Fc.2.1 ⊆ rightWedge d) := by
  obtain ⟨τ, -, K, Q, ϑ, hK, hQ, hϑ, lpa, lqa, lpb, lqb, lpc, lqc, lTb, lTc⟩ :=
    packets_asymptotics hm hd
  -- the three families of test functions
  set A : ℕ → Packet := packA m τ with hA
  set B : ℕ → Packet := packB m d τ with hB
  set C : ℕ → Packet := fun n => (packC m τ n).bar with hC
  have zA : ∀ n, (A n).ζ = zeta0 := fun _ => rfl
  have zA' : ∀ n, (A n).bar.ζ = fun z => conj (zeta0 z) := fun _ => rfl
  have zB : ∀ n, (B n).ζ = fun z => conj (zeta0 z) := fun _ => rfl
  have zB' : ∀ n, (B n).bar.ζ = zeta0 := fun n => by
    funext z; change conj (conj (zeta0 z)) = _; rw [conj_conj]
  have zC : ∀ n, (C n).ζ = fun z => conj (zeta0 z) := fun _ => rfl
  have zC'' : ∀ n, (packC m τ n).ζ = zeta0 := fun _ => rfl
  have Cbar : ∀ n, (C n).toCT.bar = (packC m τ n).toCT := fun n => by
    simp only [hC]; rw [Packet.toCT_bar, CTest.bar_bar]
  have ct := ctInner_toCT hm
  have bar := Packet.toCT_bar
  -- parameters
  set ε : ℕ → ℝ := small m with hε
  have hεp : ∀ n, 0 < ε n := small_pos m
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_small hm
  have h2 : Tendsto (fun n => ε n ^ 2) atTop (𝓝 0) := by simpa using hε0.pow 2
  have back : ∀ {y : ℕ → ℝ} {a : ℝ}, Tendsto (fun n => y n / ε n ^ 2) atTop (𝓝 a) →
      Tendsto y atTop (𝓝 0) := fun {y a} hy => by
    have := hy.mul h2
    rw [mul_zero] at this
    exact this.congr fun n => div_mul_cancel₀ _ (pow_ne_zero 2 (hεp n).ne')
  set pa : ℕ → ℝ := fun n => (ctInner m (A n).toCT (A n).toCT).re with hpa
  set qa : ℕ → ℝ := fun n => (ctInner m (A n).toCT.bar (A n).toCT.bar).re with hqa
  set pb : ℕ → ℝ := fun n => (ctInner m (B n).toCT (B n).toCT).re with hpb
  set qb : ℕ → ℝ := fun n => (ctInner m (B n).toCT.bar (B n).toCT.bar).re with hqb
  set pc : ℕ → ℝ := fun n => (ctInner m (C n).toCT (C n).toCT).re with hpc
  set qc : ℕ → ℝ := fun n => (ctInner m (C n).toCT.bar (C n).toCT.bar).re with hqc
  set Tb : ℕ → ℂ := fun n => ampInner m (A n).bar (B n) with hTb
  set Tc : ℕ → ℂ := fun n => ampInner m (packC m τ n) (A n) with hTc
  have toRe : ∀ {z : ℕ → ℂ} {c : ℝ}, Tendsto z atTop (𝓝 (c : ℂ)) →
      Tendsto (fun n => (z n).re) atTop (𝓝 c) := fun {z c} h => by
    have := (continuous_re.tendsto _).comp h
    rwa [ofReal_re] at this
  have Lpa : Tendsto (fun n => pa n / ε n ^ 2) atTop (𝓝 (K * Q)) := by
    simp only [hpa, ct]; exact tendsto_re_div lpa
  have Lqa : Tendsto qa atTop (𝓝 K) := by simp only [hqa, ← bar, ct]; exact toRe lqa
  have Lpb : Tendsto (fun n => pb n / ε n ^ 2) atTop (𝓝 K) := by
    simp only [hpb, ct]; exact tendsto_re_div lpb
  have Lqb : Tendsto qb atTop (𝓝 (K * Q)) := by simp only [hqb, ← bar, ct]; exact toRe lqb
  have Lpc : Tendsto pc atTop (𝓝 0) := by
    simp only [hpc, ct]; exact toRe (by simpa using lpc)
  have Lqc : Tendsto qc atTop (𝓝 (K * Q)) := by simp only [hqc, Cbar, ct]; exact toRe lqc
  have hKQ : 0 < K * Q := mul_pos hK hQ
  have LCa : Tendsto (fun n => qa n - pa n) atTop (𝓝 K) := by simpa using Lqa.sub (back Lpa)
  have LCb : Tendsto (fun n => qb n - pb n) atTop (𝓝 (K * Q)) := by simpa using Lqb.sub (back Lpb)
  have LCc : Tendsto (fun n => qc n - pc n) atTop (𝓝 (K * Q)) := by simpa using Lqc.sub Lpc
  have Lna : Tendsto (fun n => pa n / (qa n - pa n) / ε n ^ 2) atTop (𝓝 Q) := by
    have := Lpa.div LCa hK.ne'
    rw [mul_div_cancel_left₀ _ hK.ne'] at this
    exact this.congr fun n => div_right_comm _ _ _
  have Lnb : Tendsto (fun n => pb n / (qb n - pb n) / ε n ^ 2) atTop (𝓝 (1 / Q)) := by
    have := Lpb.div LCb hKQ.ne'
    have e : K / (K * Q) = 1 / Q := by field_simp
    rw [e] at this
    exact this.congr fun n => div_right_comm _ _ _
  have Lnc : Tendsto (fun n => pc n / (qc n - pc n)) atTop (𝓝 0) := by
    have : Tendsto (fun n => pc n / (qc n - pc n)) atTop (𝓝 (0 / (K * Q))) :=
      Lpc.div LCc hKQ.ne'
    rwa [zero_div] at this
  have hsq : Real.sqrt (K * (K * Q)) = K * Real.sqrt Q := by
    rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg K), Real.sqrt_mul_self hK.le]
  have hKc : (K : ℂ) ≠ 0 := ofReal_ne_zero.mpr hK.ne'
  have hsQ : (Real.sqrt Q : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hQ).ne'
  have LMb : Tendsto (fun n => Tb n / ((Real.sqrt ((qa n - pa n) * (qb n - pb n)) : ℝ) : ℂ)
      / (ε n : ℂ)) atTop (𝓝 (ϑ / (Real.sqrt Q : ℂ))) := by
    have := tendsto_corr hK hKQ lTb LCa LCb
    rw [hsq, ofReal_mul, mul_div_mul_left _ _ hKc] at this
    exact this
  have LMc : Tendsto (fun n => Tc n / ((Real.sqrt ((qa n - pa n) * (qc n - pc n)) : ℝ) : ℂ)
      / (ε n : ℂ)) atTop (𝓝 ((Real.sqrt Q : ℝ) : ℂ)) := by
    have h := tendsto_corr hK hKQ lTc LCa LCc
    have e : ((K * Q : ℝ) : ℂ) / ((Real.sqrt (K * (K * Q)) : ℝ) : ℂ) = (Real.sqrt Q : ℂ) := by
      rw [hsq, ofReal_mul, ofReal_mul, mul_div_mul_left _ _ hKc, div_eq_iff hsQ, ← ofReal_mul,
        Real.mul_self_sqrt hQ.le]
    rw [e] at h
    exact h
  obtain ⟨β, hβ, hev⟩ := chshForm_eventually hQ hϑ hεp hε0 Lna Lnb Lnc LMb LMc
  -- the correlations are small, so the determinants are positive
  have small1 : ∀ {M : ℕ → ℂ} {l : ℂ} {x y : ℕ → ℝ}, Tendsto (fun n => M n / (ε n : ℂ)) atTop (𝓝 l)
      → Tendsto x atTop (𝓝 0) → Tendsto y atTop (𝓝 0) →
      ∀ᶠ n in atTop, ‖M n‖ ^ 2 < (1 + x n) * (1 + y n) := fun {M l x y} hM hx hy => by
    have h1 : Tendsto M atTop (𝓝 0) := by
      have := hM.mul ((continuous_ofReal.tendsto 0).comp hε0)
      simp only [ofReal_zero, mul_zero, Function.comp] at this
      exact this.congr fun n => div_mul_cancel₀ _ (ofReal_ne_zero.mpr (hεp n).ne')
    have h3 : Tendsto (fun n => ‖M n‖ ^ 2) atTop (𝓝 0) := by simpa using h1.norm.pow 2
    have h4 : Tendsto (fun n => (1 + x n) * (1 + y n)) atTop (𝓝 1) := by
      simpa using (hx.const_add 1).mul (hy.const_add 1)
    exact h3.eventually_lt h4 one_pos
  have e1 := small1 LMb (back Lna) (back Lnb)
  have e2 := small1 LMc (back Lna) Lnc
  have ltlem : ∀ {p q : ℕ → ℝ} {c : ℝ}, 0 < c → Tendsto (fun n => q n - p n) atTop (𝓝 c) →
      ∀ᶠ n in atTop, p n < q n := fun hc h => by
    filter_upwards [h.eventually (lt_mem_nhds hc)] with n hn; linarith
  obtain ⟨n, hn, m1, m2, l1, l2, l3, sC⟩ := (hev.and (e1.and (e2.and ((ltlem hK LCa).and
    ((ltlem hKQ LCb).and ((ltlem hKQ LCc).and
        (packC_support (m := m) (d := d) (τ := τ)))))))).exists
  have ch := fun P P' => @ampInner_charge m hm P P'
  refine ⟨(A n).toCT, (B n).toCT, (C n).toCT, ⟨pa n, qa n, pb n, qb n, pc n, qc n, Tb n, Tc n,
    Real.sqrt Q * ε n, β, gaugeMode_of hm _ ?_ l1, gaugeMode_of hm _ ?_ l2, gaugeMode_of hm _ ?_ l3,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, m1, m2, hβ, hn⟩, ?_, ?_, ?_⟩
  · rw [← bar, ct]; exact (ch _ _ (zA n) (zA' n)).2
  · rw [← bar, ct]; exact (ch _ _ (zB' n) (zB n)).1
  · rw [Cbar, ct]; exact (ch _ _ (zC'' n) (zC n)).1
  · rw [← bar, ct]
  · rw [← bar, ct]
    exact (ampInner_local hm (A n) (B n) rfl rfl rfl hd.le).symm
  · rw [ct]; exact (ch _ _ (zA n) (zB n)).1
  · rw [← bar, ← bar, ct]; exact (ch _ _ (zB' n) (zA' n)).2
  · have h := ampInner_local hm (A n) (C n) rfl rfl rfl le_rfl
    rw [← bar, ct, h, ← ct, bar, Cbar, ct]
  · rw [Cbar, ct]
  · rw [ct]; exact (ch _ _ (zA n) (zC n)).1
  · rw [Cbar, ← bar, ct]; exact (ch _ _ (zC'' n) (zA' n)).2
  · exact Packet.support_left _ rfl rfl
  · exact Packet.support_right _ rfl (packB_support n)
  · exact Packet.support_right _ rfl sC

end N16
