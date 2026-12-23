import N16.Violation.CoherentStates

/-!
# The CHSH value of the coherent-state observables for rare excitations

`chshForm_eventually`: the value exceeds two when the mean occupation numbers are of order `ε²`, the
correlations of order `ε`, and `ε` is small.

Paper: Lemma 3 in Section 3.
-/

open scoped ComplexConjugate
open Filter Topology

namespace N16

lemma mul_inv_eq_cancel (a D : ℝ) {e : ℝ} (he : e ≠ 0) : a * D⁻¹ = a * e / D / e := by
  rw [div_right_comm, mul_div_cancel_right₀ _ he, div_eq_mul_inv]

/-- First-order expansion of `e^{-x}/(1+u)` when `x` and `u` are of order `ε²`. -/
lemma tendsto_exp_div {ε x u : ℕ → ℝ} {c c' : ℝ} (hε : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hx : Tendsto (fun n => x n / ε n ^ 2) atTop (𝓝 c))
    (hu : Tendsto (fun n => u n / ε n ^ 2) atTop (𝓝 c')) :
    Tendsto (fun n => (Real.exp (-x n) / (1 + u n) - 1) / ε n ^ 2) atTop (𝓝 (-(c + c'))) := by
  have h2 : Tendsto (fun n => ε n ^ 2) atTop (𝓝 0) := by simpa using hε0.pow 2
  have back : ∀ {y : ℕ → ℝ} {a : ℝ}, Tendsto (fun n => y n / ε n ^ 2) atTop (𝓝 a) →
      Tendsto y atTop (𝓝 0) := fun {y a} hy => by
    have := hy.mul h2
    rw [mul_zero] at this
    exact this.congr fun n => div_mul_cancel₀ _ (pow_ne_zero 2 (hε n).ne')
  have hx0 := back hx
  have hu0 := back hu
  have hd : Tendsto (fun n => dslope Real.exp 0 (-x n)) atTop (𝓝 1) := by
    have hc : ContinuousAt (dslope Real.exp 0) 0 :=
      continuousAt_dslope_same.mpr Real.differentiableAt_exp
    have : Tendsto (fun n => -x n) atTop (𝓝 0) := by simpa using hx0.neg
    have := hc.tendsto.comp this
    simpa [dslope_same, Function.comp_def] using this
  have hinv : Tendsto (fun n => (1 + u n)⁻¹) atTop (𝓝 1) := by
    have : Tendsto (fun n => 1 + u n) atTop (𝓝 1) := by simpa using hu0.const_add 1
    simpa using this.inv₀ one_ne_zero
  have key : Tendsto (fun n => (-(x n / ε n ^ 2) * dslope Real.exp 0 (-x n) - u n / ε n ^ 2)
      * (1 + u n)⁻¹) atTop (𝓝 ((-c * 1 - c') * 1)) :=
    (((hx.neg).mul hd).sub hu).mul hinv
  have hpos : ∀ᶠ n in atTop, 0 < 1 + u n := by
    have : Tendsto (fun n => 1 + u n) atTop (𝓝 1) := by simpa using hu0.const_add 1
    exact this.eventually (lt_mem_nhds one_pos)
  have e1 : (-c * 1 - c') * 1 = -(c + c') := by ring
  rw [e1] at key
  refine key.congr' ?_
  filter_upwards [hpos] with n hn
  have h1 : Real.exp (-x n) - 1 = -x n * dslope Real.exp 0 (-x n) := by
    have := sub_smul_dslope Real.exp 0 (-x n)
    simpa [smul_eq_mul] using this.symm
  have h3 := (hε n).ne'
  have h4 : Real.exp (-x n) = 1 + -x n * dslope Real.exp 0 (-x n) := by linarith
  rw [h4]
  field_simp
  ring

/-- First-order expansion of `e^{x} - e^{-x}`. -/
lemma tendsto_two_sinh {δ y : ℕ → ℝ} {c : ℝ} (hδ : ∀ n, δ n ≠ 0) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hy : Tendsto (fun n => y n / δ n) atTop (𝓝 c)) :
    Tendsto (fun n => (Real.exp (y n) - Real.exp (-y n)) / δ n) atTop (𝓝 (2 * c)) := by
  have hy0 : Tendsto y atTop (𝓝 0) := by
    have := hy.mul hδ0
    rw [mul_zero] at this
    exact this.congr fun n => div_mul_cancel₀ _ (hδ n)
  have hc : ContinuousAt (dslope Real.exp 0) 0 :=
    continuousAt_dslope_same.mpr Real.differentiableAt_exp
  have h1 : Tendsto (fun n => dslope Real.exp 0 (y n)) atTop (𝓝 1) := by
    simpa [dslope_same, Function.comp_def] using hc.tendsto.comp hy0
  have h2 : Tendsto (fun n => dslope Real.exp 0 (-y n)) atTop (𝓝 1) := by
    have : Tendsto (fun n => -y n) atTop (𝓝 0) := by simpa using hy0.neg
    simpa [dslope_same, Function.comp_def] using hc.tendsto.comp this
  have key := hy.mul (h1.add h2)
  have e : c * (1 + 1) = 2 * c := by ring
  rw [e] at key
  refine key.congr fun n => ?_
  have a1 := sub_smul_dslope Real.exp 0 (y n)
  have a2 := sub_smul_dslope Real.exp 0 (-y n)
  simp only [sub_zero, smul_eq_mul, Real.exp_zero] at a1 a2
  have : Real.exp (y n) - Real.exp (-y n)
      = y n * (dslope Real.exp 0 (y n) + dslope Real.exp 0 (-y n)) := by linarith
  rw [this]; ring

theorem chshForm_eventually {Q : ℝ} (hQ : 0 < Q) {ϑ : ℂ} (hϑ : 3 / 4 < ‖ϑ‖ ^ 2)
    {ε na nb nc : ℕ → ℝ} {Mb Mc : ℕ → ℂ} (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (ha : Tendsto (fun n => na n / ε n ^ 2) atTop (𝓝 Q))
    (hb : Tendsto (fun n => nb n / ε n ^ 2) atTop (𝓝 (1 / Q)))
    (hc : Tendsto nc atTop (𝓝 0))
    (hMb : Tendsto (fun n => Mb n / (ε n : ℂ)) atTop (𝓝 (ϑ / (Real.sqrt Q : ℂ))))
    (hMc : Tendsto (fun n => Mc n / (ε n : ℂ)) atTop (𝓝 ((Real.sqrt Q : ℝ) : ℂ))) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ n in atTop,
      2 < chshForm (na n) (nb n) (nc n) (Mb n) (Mc n) (Real.sqrt Q * ε n) β := by
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hsQ2 : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ.le
  -- choice of `β`
  set δ : ℝ := (4 * ‖ϑ‖ ^ 2 - 2) / (8 * Q ^ 2) with hδdef
  have hδ : 0 < δ := by
    have : 0 < 4 * ‖ϑ‖ ^ 2 - 2 := by linarith
    positivity
  set β : ℝ := Real.sqrt δ with hβdef
  have hβ : 0 < β := Real.sqrt_pos.mpr hδ
  have hβ2 : β ^ 2 = δ := Real.sq_sqrt hδ.le
  set s : ℝ := Real.sqrt (1 - Real.exp (-4 * β ^ 2)) with hsdef
  have hs1 : 0 < 1 - Real.exp (-4 * β ^ 2) := by
    have : Real.exp (-4 * β ^ 2) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith [pow_pos hβ 2])
    linarith
  have hs : 0 < s := Real.sqrt_pos.mpr hs1
  have hs2 : s ≤ 2 * β := by
    rw [hsdef, Real.sqrt_le_left (by positivity)]
    have := Real.add_one_le_exp (-4 * β ^ 2)
    nlinarith
  have hkappa : 1 - δ ≤ 2 * β * Real.exp (-β ^ 2) / s := by
    rw [le_div_iff₀ hs]
    have h1 := Real.add_one_le_exp (-β ^ 2)
    have h2 : 0 < Real.exp (-β ^ 2) := Real.exp_pos _
    calc (1 - δ) * s ≤ Real.exp (-β ^ 2) * s := by
          refine mul_le_mul_of_nonneg_right ?_ hs.le; rw [← hβ2]; linarith
      _ ≤ Real.exp (-β ^ 2) * (2 * β) := mul_le_mul_of_nonneg_left hs2 h2.le
      _ = _ := by ring
  refine ⟨β, hβ, ?_⟩
  have h2 : Tendsto (fun n => ε n ^ 2) atTop (𝓝 0) := by simpa using hε0.pow 2
  have hε2 : ∀ n, ε n ^ 2 ≠ 0 := fun n => pow_ne_zero 2 (hε n).ne'
  have back : ∀ {y : ℕ → ℝ} {a : ℝ}, Tendsto (fun n => y n / ε n ^ 2) atTop (𝓝 a) →
      Tendsto y atTop (𝓝 0) := fun {y a} hy => by
    have := hy.mul h2
    rw [mul_zero] at this
    exact this.congr fun n => div_mul_cancel₀ _ (hε2 n)
  have ha0 := back ha
  have hb0 := back hb
  -- squares of the correlations
  have hMb2 : Tendsto (fun n => ‖Mb n‖ ^ 2 / ε n ^ 2) atTop (𝓝 (‖ϑ‖ ^ 2 / Q)) := by
    have := (hMb.norm).pow 2
    have e : ‖ϑ / (Real.sqrt Q : ℂ)‖ ^ 2 = ‖ϑ‖ ^ 2 / Q := by
      rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg hsQ.le, hsQ2]
    rw [e] at this
    refine this.congr fun n => ?_
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (hε n).le]
  have hMc2 : Tendsto (fun n => ‖Mc n‖ ^ 2) atTop (𝓝 0) := by
    have := (hMc.norm).pow 2
    refine back (a := ‖((Real.sqrt Q : ℝ) : ℂ)‖ ^ 2) (this.congr fun n => ?_)
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (hε n).le]
  have hMcre : Tendsto (fun n => (Mc n).re / ε n) atTop (𝓝 (Real.sqrt Q)) := by
    have := (Complex.continuous_re.tendsto _).comp hMc
    simp only [Complex.ofReal_re] at this
    refine this.congr fun n => ?_
    simp [Function.comp, Complex.div_ofReal_re]
  -- the two determinants
  set Db : ℕ → ℝ := fun n => (1 + na n) * (1 + nb n) - ‖Mb n‖ ^ 2 with hDb
  set Dc : ℕ → ℝ := fun n => (1 + na n) * (1 + nc n) - ‖Mc n‖ ^ 2 with hDc
  have hDbl : Tendsto (fun n => (Db n - 1) / ε n ^ 2) atTop (𝓝 (Q + 1 / Q - ‖ϑ‖ ^ 2 / Q)) := by
    have := ((ha.add hb).add (ha.mul hb0)).sub hMb2
    rw [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    simp only [hDb]; ring
  have hDb1 : Tendsto Db atTop (𝓝 1) := by
    have := (back hDbl).const_add 1
    simpa using this
  have hDc1 : Tendsto Dc atTop (𝓝 1) := by
    have h := ((ha0.const_add 1).mul (hc.const_add 1)).sub hMc2
    simpa using h
  have hDb0 : ∀ᶠ n in atTop, 0 < Db n := hDb1.eventually (lt_mem_nhds one_pos)
  have hDc0 : ∀ᶠ n in atTop, 0 < Dc n := hDc1.eventually (lt_mem_nhds one_pos)
  -- the four terms
  have t1 : Tendsto (fun n => (phi2 (na n) (nb n) (Mb n) (Real.sqrt Q * ε n) 0 - 1) / ε n ^ 2)
      atTop (𝓝 (-(Q + (Q + 1 / Q - ‖ϑ‖ ^ 2 / Q)))) := by
    have hx : Tendsto (fun n => ((1 + nb n) * (Real.sqrt Q * ε n) ^ 2 / Db n) / ε n ^ 2) atTop
        (𝓝 Q) := by
      have := ((hb0.const_add 1).mul_const Q).mul (hDb1.inv₀ one_ne_zero)
      simp only [add_zero, one_mul, inv_one, mul_one] at this
      refine this.congr fun n => ?_
      rw [mul_pow, hsQ2, ← mul_assoc]; exact mul_inv_eq_cancel _ _ (hε2 n)
    refine (tendsto_exp_div hε hε0 hx hDbl).congr fun n => ?_
    simp only [phi2, hDb]
    congr 3
    · congr 1; ring
    · ring
  have t2 : Tendsto (fun n => (Real.exp (-(Real.sqrt Q * ε n) ^ 2 / (1 + na n)) / (1 + na n) - 1)
      / ε n ^ 2) atTop (𝓝 (-(Q + Q))) := by
    have hx : Tendsto (fun n => ((Real.sqrt Q * ε n) ^ 2 / (1 + na n)) / ε n ^ 2) atTop
        (𝓝 Q) := by
      have h1 : Tendsto (fun n => 1 + na n) atTop (𝓝 1) := by simpa using ha0.const_add 1
      have := (h1.inv₀ one_ne_zero).const_mul Q
      simp only [inv_one, mul_one] at this
      refine this.congr fun n => ?_
      rw [mul_pow, hsQ2]; exact mul_inv_eq_cancel _ _ (hε2 n)
    refine (tendsto_exp_div hε hε0 hx ha).congr fun n => ?_
    rw [neg_div]
  have t3 : Tendsto (fun n => (1 / (1 + nb n) - 1) / ε n ^ 2) atTop (𝓝 (-(0 + 1 / Q))) := by
    have hx : Tendsto (fun n => (0 : ℝ) / ε n ^ 2) atTop (𝓝 0) := by simp
    refine (tendsto_exp_div (x := fun _ => 0) hε hε0 hx hb).congr fun n => ?_
    simp
  have t4 : Tendsto (fun n => (phi2 (na n) (nc n) (Mc n) (Real.sqrt Q * ε n) β
      - phi2 (na n) (nc n) (Mc n) (Real.sqrt Q * ε n) (-β)) / ε n ^ 2) atTop
      (𝓝 (Real.exp (-β ^ 2) * (2 * (2 * Q * β)))) := by
    have hy : Tendsto (fun n => (2 * (Real.sqrt Q * ε n) * β * (Mc n).re / Dc n) / ε n ^ 2) atTop
        (𝓝 (2 * Q * β)) := by
      have := (hMcre.const_mul (2 * Real.sqrt Q * β)).mul (hDc1.inv₀ one_ne_zero)
      have e : 2 * Real.sqrt Q * β * Real.sqrt Q * 1⁻¹ = 2 * Q * β := by
        rw [inv_one, mul_one]; linear_combination (2 * β) * hsQ2
      rw [e] at this
      refine this.congr fun n => ?_
      have := (hε n).ne'
      field_simp
    have hsh := tendsto_two_sinh hε2 h2 hy
    have hpre : Tendsto (fun n => Real.exp (-((1 + nc n) * (Real.sqrt Q * ε n) ^ 2
        + (1 + na n) * β ^ 2) / Dc n) / Dc n) atTop (𝓝 (Real.exp (-β ^ 2))) := by
      have hα : Tendsto (fun n => (Real.sqrt Q * ε n) ^ 2) atTop (𝓝 0) := by
        simpa using (hε0.const_mul (Real.sqrt Q)).pow 2
      have hin : Tendsto (fun n => -((1 + nc n) * (Real.sqrt Q * ε n) ^ 2
          + (1 + na n) * β ^ 2) / Dc n) atTop (𝓝 (-β ^ 2)) := by
        have h : Tendsto (fun n => -((1 + nc n) * (Real.sqrt Q * ε n) ^ 2
            + (1 + na n) * β ^ 2) / Dc n) atTop (𝓝 (-((1 + 0) * 0 + (1 + 0) * β ^ 2) / 1)) :=
          (((hc.const_add 1).mul hα).add ((ha0.const_add 1).mul_const (β ^ 2))).neg.div
            hDc1 one_ne_zero
        have e : -((1 + 0) * 0 + (1 + 0) * β ^ 2) / 1 = -β ^ 2 := by ring
        rwa [e] at h
      have h : Tendsto (fun n => Real.exp (-((1 + nc n) * (Real.sqrt Q * ε n) ^ 2
          + (1 + na n) * β ^ 2) / Dc n) / Dc n) atTop (𝓝 (Real.exp (-β ^ 2) / 1)) :=
        ((Real.continuous_exp.tendsto _).comp hin).div hDc1 one_ne_zero
      rwa [div_one] at h
    refine (hpre.mul hsh).congr fun n => ?_
    have hexp : ∀ b : ℝ, phi2 (na n) (nc n) (Mc n) (Real.sqrt Q * ε n) b
        = Real.exp (-((1 + nc n) * (Real.sqrt Q * ε n) ^ 2 + (1 + na n) * b ^ 2) / Dc n) / Dc n
          * Real.exp (2 * (Real.sqrt Q * ε n) * b * (Mc n).re / Dc n) := fun b => by
      simp only [phi2, hDc]
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      congr 2
      ring
    rw [hexp β, hexp (-β)]
    have e1 : 2 * (Real.sqrt Q * ε n) * -β * (Mc n).re / Dc n
        = -(2 * (Real.sqrt Q * ε n) * β * (Mc n).re / Dc n) := by ring
    rw [e1, neg_sq]
    ring
  -- the sum
  have total := (((t1.const_mul 4).sub (t2.const_mul 2)).sub (t3.const_mul 2)).add
    (t4.const_mul (2 / s))
  set Lim : ℝ := 4 * -(Q + (Q + 1 / Q - ‖ϑ‖ ^ 2 / Q)) - 2 * -(Q + Q) - 2 * -(0 + 1 / Q)
    + 2 / s * (Real.exp (-β ^ 2) * (2 * (2 * Q * β))) with hLim
  have hLpos : 0 < Lim := by
    have e : Lim = -4 * Q * (1 - 2 * β * Real.exp (-β ^ 2) / s) + (4 * ‖ϑ‖ ^ 2 - 2) / Q := by
      rw [hLim]; field_simp; ring
    have e2 : (4 * ‖ϑ‖ ^ 2 - 2) / Q = 8 * Q * δ := by rw [hδdef]; field_simp
    rw [e, e2]
    nlinarith [mul_pos hQ hδ]
  filter_upwards [total.eventually (lt_mem_nhds hLpos)] with n hn
  have hpos : 0 < ε n ^ 2 := pow_pos (hε n) 2
  have key := mul_pos hn hpos
  have hexpand : (4 * ((phi2 (na n) (nb n) (Mb n) (Real.sqrt Q * ε n) 0 - 1) / ε n ^ 2)
      - 2 * ((Real.exp (-(Real.sqrt Q * ε n) ^ 2 / (1 + na n)) / (1 + na n) - 1) / ε n ^ 2)
      - 2 * ((1 / (1 + nb n) - 1) / ε n ^ 2)
      + 2 / s * ((phi2 (na n) (nc n) (Mc n) (Real.sqrt Q * ε n) β
        - phi2 (na n) (nc n) (Mc n) (Real.sqrt Q * ε n) (-β)) / ε n ^ 2)) * ε n ^ 2
      = (chshForm (na n) (nb n) (nc n) (Mb n) (Mc n) (Real.sqrt Q * ε n) β - 2) / 2 := by
    simp only [chshForm, ← hsdef]
    have h3 := (hε n).ne'
    have h4 := hs.ne'
    field_simp
    ring
  rw [hexpand] at key
  linarith

end N16
