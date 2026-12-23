import N16.Violation.ProfileLimits

/-!
# The waves of the Gaussian packets and the constants

The waves of cut Gaussian packets, families of packets with a dominated limit (`Fam`), the Gaussian
integrals that fix the packet width `τ`, and the transverse integral `I0`.

Paper: Section 5.
-/

open scoped ComplexConjugate ContDiff
open VacuumBellSeparation Complex MeasureTheory Filter Topology

namespace N16

/-! ### Gaussian profiles -/

lemma gss_shift (τ s c : ℝ) : gss τ (s + I * c) =
    ((Real.exp (c ^ 2 / (2 * τ ^ 2)) * Real.exp (-(s ^ 2 / (2 * τ ^ 2))) : ℝ) : ℂ)
      * cexp (((-(s * c / τ ^ 2) : ℝ) : ℂ) * I) := by
  unfold gss
  rw [ofReal_mul, ofReal_exp, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  have : ((s : ℂ) + I * c) ^ 2 = s ^ 2 - c ^ 2 + 2 * s * c * I := by
    linear_combination (c : ℂ) ^ 2 * I_sq
  rw [this]
  rcases eq_or_ne τ 0 with h | h
  · subst h; simp
  · have h' : (τ : ℂ) ≠ 0 := by exact_mod_cast h
    field_simp; ring

lemma norm_gss (τ s c : ℝ) : ‖gss τ (s + I * c)‖ =
    Real.exp (c ^ 2 / (2 * τ ^ 2)) * Real.exp (-(s ^ 2 / (2 * τ ^ 2))) := by
  rw [gss_shift, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg (by positivity)]

lemma continuous_gss (τ c : ℝ) : Continuous fun s : ℝ => gss τ (s + I * c) := by
  unfold gss; fun_prop

lemma gss_decay {τ : ℝ} (hτ : 0 < τ) (c : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ s : ℝ, ‖gss τ (s + I * c)‖ ≤ C / (1 + s ^ 2) := by
  refine ⟨Real.exp (c ^ 2 / (2 * τ ^ 2)) * (1 + 2 * τ ^ 2), by positivity, fun s => ?_⟩
  rw [norm_gss, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  have h := Real.add_one_le_exp (s ^ 2 / (2 * τ ^ 2))
  have h1 : (1 + 2 * τ ^ 2) * (s ^ 2 / (2 * τ ^ 2) + 1) = 1 + s ^ 2 +
      (2 * τ ^ 2 + s ^ 2 / (2 * τ ^ 2)) := by
    field_simp; ring
  have h2 : 0 ≤ 2 * τ ^ 2 + s ^ 2 / (2 * τ ^ 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 + 2 * τ ^ 2)]

lemma conj_gss_mul (τ s c : ℝ) : conj (gss τ (s + I * c)) * gss τ (s + I * c) =
    ((Real.exp (c ^ 2 / τ ^ 2) * Real.exp (-(s ^ 2 / τ ^ 2)) : ℝ) : ℂ) := by
  rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, norm_gss, mul_pow, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul]
  have e1 : ((2 : ℕ) : ℝ) * (c ^ 2 / (2 * τ ^ 2)) = c ^ 2 / τ ^ 2 := by push_cast; ring
  have e2 : ((2 : ℕ) : ℝ) * -(s ^ 2 / (2 * τ ^ 2)) = -(s ^ 2 / τ ^ 2) := by push_cast; ring
  rw [e1, e2]

lemma conj_gpack (τ c q L s : ℝ) : conj (gpack τ c q L s) = gpack τ (-c) (-q) L s := by
  unfold gpack gss
  simp only [map_mul, conj_ofReal, ← Complex.exp_conj, map_div₀, map_neg, map_pow, map_add, conj_I,
      map_ofNat]
  have e1 : (s : ℂ) + -I * c = s + I * ((-c : ℝ) : ℂ) := by push_cast; ring
  have e2 : -I * ((q * s : ℝ) : ℂ) = I * ((-q * s : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2]

/-! ### The waves of the packets -/

/-- The phase `e^{ibpθ}`, `p = mY`. -/
noncomputable def ph (m b : ℝ) (n : ℕ) (θ : ℝ) : ℂ := cexp (I * ((b * (m * scale n) * θ : ℝ) : ℂ))

lemma norm_ph (m b : ℝ) (n : ℕ) (θ : ℝ) : ‖ph m b n θ‖ = 1 := by
  rw [ph, mul_comm, norm_exp_ofReal_mul_I]

lemma gwave_eq (m τ b σ c : ℝ) (L : ℕ → ℝ) (n : ℕ) (k : ℝ × ℝ) (θ : ℝ) :
    ∫ s : ℝ, gpack τ c (b * (m * scale n)) (L n) s
        * lap (etaY (scale n)) ((σ * mu m k * Real.sinh (θ - s) : ℝ) : ℂ)
      = ph m b n θ * core m b σ (fun n s => cut (s / L n)) (fun s => gss τ (s + I * c)) n k θ :=
  core_eq m b σ (fun n s => cut (s / L n)) (fun s => gss τ (s + I * c)) n k θ

lemma gwave_uncut (m τ b σ c : ℝ) (n : ℕ) (k : ℝ × ℝ) (θ : ℝ) :
    ∫ s : ℝ, gss τ (s + I * c) * cexp (I * ((b * (m * scale n) * s : ℝ) : ℂ))
        * lap (etaY (scale n)) ((σ * mu m k * Real.sinh (θ - s) : ℝ) : ℂ)
      = ph m b n θ * core m b σ (fun _ _ => 1) (fun s => gss τ (s + I * c)) n k θ := by
  have := core_eq m b σ (fun _ _ => 1) (fun s => gss τ (s + I * c)) n k θ
  simpa only [ofReal_one, one_mul, ph] using this

/-- The value `(2π/μ) η₀(x m/μ)`. -/
noncomputable def limM (m x : ℝ) (k : ℝ × ℝ) : ℝ := 2 * Real.pi / mu m k * eta0 (x * (m / mu m k))

lemma cut_core_lim {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (b : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (c : ℝ)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
    Lim (core m b σ (fun n s => cut (s / L n)) (fun s => gss τ (s + I * c)))
      (fun k θ => gss τ (θ + I * c) * (limM m (b * σ) k : ℂ)) := by
  refine core_lim hm b hσ (fun n => cut.continuous.comp (by fun_prop)) (fun n s => ?_)
    (fun x x0 hx => ?_) (continuous_gss τ c) (gss_decay hτ c)
  · show |cut (s / L n)| ≤ 1
    rw [abs_of_nonneg cut.nonneg]; exact cut.le_one
  · have h1 : Tendsto (fun n => x n / L n) atTop (𝓝 0) := hx.div_atTop hL
    have h2 := (cut.continuous.tendsto 0).comp h1
    rwa [cut_eq_one (by simp)] at h2

/-- The limit of the wave of a packet that is `O(ε)`, from a contour shift identity. -/
lemma shifted_lim {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (b : ℝ) {σ σ' : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hσ' : σ' = 1 ∨ σ' = -1) (c c' : ℝ)
    (hs : ∀ n k θ, ∫ s : ℝ, gss τ (s + I * c) * cexp (I * ((b * (m * scale n) * s : ℝ) : ℂ))
        * lap (etaY (scale n)) ((σ * mu m k * Real.sinh (θ - s) : ℝ) : ℂ)
      = (small m n : ℂ) * ∫ s : ℝ, gss τ (s + I * c') * cexp (I * ((b * (m * scale n) * s : ℝ) : ℂ))
        * lap (etaY (scale n)) ((σ' * mu m k * Real.sinh (θ - s) : ℝ) : ℂ)) :
    ∃ r, Lim r (fun k θ => gss τ (θ + I * c') * (limM m (b * σ') k : ℂ)) ∧
      ∀ n k θ, ∫ s : ℝ, gpack τ c (b * (m * scale n)) (scale n) s
        * lap (etaY (scale n)) ((σ * mu m k * Real.sinh (θ - s) : ℝ) : ℂ)
        = (small m n : ℂ) * ph m b n θ * r n k θ := by
  have hsm : ∀ n, 0 < small m n := fun n => Real.exp_pos _
  have hsm' : ∀ n, (small m n : ℂ) ≠ 0 := fun n => by exact_mod_cast (hsm n).ne'
  have L1 : Lim (core m b σ' (fun _ _ => 1) (fun s => gss τ (s + I * c')))
      (fun k θ => gss τ (θ + I * c') * (limM m (b * σ') k : ℂ)) :=
    core_lim hm b hσ' (fun n => continuous_const) (fun n s => by simp)
      (fun _ _ _ => tendsto_const_nhds) (continuous_gss τ c') (gss_decay hτ c')
  have L2 := cut_core_lim (τ := τ) hm hτ b hσ c tendsto_scale
  obtain ⟨δ, hδ, hd⟩ := cut_error (b := 1 / (4 * τ ^ 2)) (D := Real.exp (c ^ 2 / (2 * τ ^ 2))) hm
    (by positivity) (Real.exp_pos _).le
  refine ⟨fun n k θ => (small m n : ℂ)⁻¹ *
    core m b σ (fun n s => cut (s / scale n)) (fun s => gss τ (s + I * c)) n k θ, ?_, fun n k θ =>
        ?_⟩
  · refine L1.perturb (fun n => stronglyMeasurable_const.mul (L2.meas n)) hδ fun n k θ => ?_
    have h := hd n (σ * mu m k) θ
        (fun s => gss τ (s + I * c) * cexp (I * ((b * (m * scale n) * s : ℝ) : ℂ)))
      (sigma_mu hσ m k) ((continuous_gss τ c).mul (by fun_prop)) (fun s => by
        rw [norm_mul, norm_gss, mul_comm I, norm_exp_ofReal_mul_I, mul_one]
        refine le_of_eq ?_
        congr 2
        field_simp; ring)
    have e1 : ∫ s : ℝ, (cut (s / scale n) : ℂ) *
        (gss τ (s + I * c) * cexp (I * ((b * (m * scale n) * s : ℝ) : ℂ)))
        * lap (etaY (scale n)) ((σ * mu m k * Real.sinh (θ - s) : ℝ) : ℂ) = _ :=
      (by congr 1; ext s; rw [gpack]; ring :
        _ = ∫ s : ℝ, gpack τ c (b * (m * scale n)) (scale n) s
        * lap (etaY (scale n)) ((σ * mu m k * Real.sinh (θ - s) : ℝ) : ℂ)).trans
        (gwave_eq m τ b σ c scale n k θ)
    rw [e1, hs, gwave_uncut] at h
    have e2 : ∀ x y : ℂ, ph m b n θ * x - (small m n : ℂ) * (ph m b n θ * y)
        = (small m n : ℂ) * ph m b n θ * ((small m n : ℂ)⁻¹ * x - y) := fun x y => by
      field_simp [hsm' n]
    rw [e2, norm_mul, norm_mul, norm_ph, mul_one, norm_real, Real.norm_of_nonneg (hsm n).le] at h
    exact le_of_mul_le_mul_left h (hsm n)
  · rw [gwave_eq m τ b σ c scale n k θ]
    field_simp [hsm' n]

/-! ### Families of packets -/

/-- The phase from the edge. -/
noncomputable def edge (m e : ℝ) (k : ℝ × ℝ) (θ : ℝ) : ℂ :=
    cexp (I * ((e * mu m k * Real.sinh θ : ℝ) : ℂ))

lemma norm_edge (m e : ℝ) (k : ℝ × ℝ) (θ : ℝ) : ‖edge m e k θ‖ = 1 := by
  rw [edge, mul_comm, norm_exp_ofReal_mul_I]

lemma continuous_edge (m e : ℝ) : Continuous (Function.uncurry (edge m e)) := by
  unfold edge Function.uncurry
  have h1 : Continuous fun x : (ℝ × ℝ) × ℝ => mu m x.1 := (mu_continuous m).comp continuous_fst
  have h2 : Continuous fun x : (ℝ × ℝ) × ℝ => Real.sinh x.2 :=
      Real.continuous_sinh.comp continuous_snd
  exact (continuous_const.mul (continuous_ofReal.comp ((continuous_const.mul h1).mul h2))).cexp

/-- Amplitudes of the form `Z(k) w e^{ibpθ} r` with a dominated limit `l` of `r`. -/
def Fam (m : ℝ) (P : ℕ → Packet) (Z : ℝ × ℝ → ℂ) (w : ℕ → ℝ) (b : ℝ) (l : ℝ × ℝ → ℝ → ℂ) : Prop :=
  ∃ r, Lim r l ∧ ∀ n k θ, (P n).amp m k θ = Z k * ((w n : ℂ) * ph m b n θ * r n k θ)

lemma Fam.of_wave {m : ℝ} {P : ℕ → Packet} {ζ : ℝ × ℝ → ℂ} {e : ℝ} (hζ : ∀ n, (P n).ζ = ζ)
    (he : ∀ n, (P n).e = e) {w : ℕ → ℝ} {b : ℝ} {r : ℕ → ℝ × ℝ → ℝ → ℂ} {l : ℝ × ℝ → ℝ → ℂ}
    (h : Lim r l) (hw : ∀ n k θ, (P n).wave (mu m k) θ = (w n : ℂ) * ph m b n θ * r n k θ) :
    Fam m P (zhat ζ) w b (fun k θ => edge m e k θ * l k θ) := by
  refine ⟨_, h.mul_unimod (continuous_edge m e) (norm_edge m e), fun n k θ => ?_⟩
  rw [Packet.amp, hw, hζ, he, edge]; ring

lemma Fam.inner {m : ℝ} {P P' : ℕ → Packet} {Z Z' : ℝ × ℝ → ℂ} {w w' : ℕ → ℝ} {b : ℝ}
    {l l' : ℝ × ℝ → ℝ → ℂ} (h : Fam m P Z w b l) (h' : Fam m P' Z' w' b l')
    (hw : ∀ n, w n ≠ 0) (hw' : ∀ n, w' n ≠ 0) (hZ : Integrable fun k => conj (Z k) * Z' k) :
    Tendsto (fun n => ampInner m (P n) (P' n) / ((w n : ℂ) * (w' n : ℂ))) atTop
      (𝓝 (((1 / (2 * (2 * Real.pi) ^ 3) : ℝ) : ℂ) *
        ∫ k, conj (Z k) * Z' k * ∫ θ, conj (l k θ) * l' k θ)) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨r', hr', e'⟩ := h'
  refine ((hr.inner hr' hZ).const_mul _).congr fun n => ?_
  have a1 : (w n : ℂ) ≠ 0 := by exact_mod_cast hw n
  have a2 : (w' n : ℂ) ≠ 0 := by exact_mod_cast hw' n
  rw [eq_div_iff (mul_ne_zero a1 a2), ampInner, mul_assoc, ← integral_mul_const]
  congr 2; ext k
  rw [← integral_const_mul, ← integral_mul_const]
  congr 1; ext θ
  have hp : conj (ph m b n θ) * ph m b n θ = 1 := by
    rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, norm_ph]; simp
  rw [e, e']
  simp only [map_mul, conj_ofReal]
  linear_combination (-(conj (Z k) * Z' k * w n * w' n * conj (r n k θ) * r' n k θ)) * hp

/-! ### Gaussian integrals and the choice of `τ` -/

lemma gauss_form (τ θ : ℝ) : Real.exp (-(θ ^ 2 / τ ^ 2)) = Real.exp (-(1 / τ ^ 2) * θ ^ 2) := by
  congr 1; ring

lemma integrable_gauss {τ : ℝ} (hτ : 0 < τ) : Integrable fun θ : ℝ => Real.exp (-(θ ^ 2 / τ ^ 2)) :=
    by
  simp_rw [gauss_form]
  exact integrable_exp_neg_mul_sq (by positivity)

/-- `∫ exp(-θ²/τ²) dθ`. -/
noncomputable def G0 (τ : ℝ) : ℝ := ∫ θ : ℝ, Real.exp (-(θ ^ 2 / τ ^ 2))

lemma G0_eq {τ : ℝ} (hτ : 0 < τ) : G0 τ = τ * √Real.pi := by
  unfold G0
  simp_rw [gauss_form]
  rw [integral_gaussian, div_div_eq_mul_div, div_one, Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_sq hτ.le]
  ring

lemma G0_pos {τ : ℝ} (hτ : 0 < τ) : 0 < G0 τ := by rw [G0_eq hτ]; positivity

lemma sinh_gauss {τ : ℝ} (hτ : 0 < τ) (h1 : τ ≤ 1) (θ : ℝ) :
    |Real.sinh θ| * Real.exp (-(θ ^ 2 / τ ^ 2)) ≤ τ * Real.exp 2 *
        Real.exp (-(1 / (2 * τ ^ 2)) * θ ^ 2) := by
  have a1 : |Real.sinh θ| ≤ |θ| * Real.exp |θ| := by
    rw [Real.abs_sinh, Real.sinh_eq]
    have h := Real.add_one_le_exp (-(2 * |θ|))
    have e : Real.exp (-|θ|) = Real.exp |θ| * Real.exp (-(2 * |θ|)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    nlinarith [Real.exp_pos |θ|]
  set u := |θ| / τ with hu
  have hu0 : 0 ≤ u := by positivity
  have hθ : |θ| = τ * u := by rw [hu]; field_simp
  have a2 : |θ| * Real.exp |θ| ≤ τ * Real.exp (2 * u) := by
    have b1 : |θ| ≤ u := by rw [hθ]; nlinarith
    have b2 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have b3 : Real.exp |θ| ≤ Real.exp u := Real.exp_le_exp.mpr b1
    calc |θ| * Real.exp |θ| ≤ (τ * u) * Real.exp u := by rw [← hθ]; gcongr
      _ ≤ (τ * Real.exp u) * Real.exp u := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  have a3 : θ ^ 2 = τ ^ 2 * u ^ 2 := by rw [← sq_abs, hθ]; ring
  refine (mul_le_mul_of_nonneg_right (a1.trans a2) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hτ.le
  rw [a3]
  have e1 : τ ^ 2 * u ^ 2 / τ ^ 2 = u ^ 2 := by field_simp
  have e2 : -(1 / (2 * τ ^ 2)) * (τ ^ 2 * u ^ 2) = -(u ^ 2 / 2) := by field_simp
  rw [e1, e2]
  nlinarith [sq_nonneg (u - 2)]

lemma sinh_gauss_integral {τ : ℝ} (hτ : 0 < τ) :
    ∫ θ : ℝ, τ * Real.exp 2 * Real.exp (-(1 / (2 * τ ^ 2)) * θ ^ 2) ≤ 2 * Real.exp 2 * τ * G0 τ :=
        by
  rw [integral_const_mul, integral_gaussian, G0_eq hτ]
  have : √(Real.pi / (1 / (2 * τ ^ 2))) ≤ 2 * (τ * √Real.pi) := by
    rw [show Real.pi / (1 / (2 * τ ^ 2)) = Real.pi * 2 * τ ^ 2 by field_simp]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have := Real.sq_sqrt Real.pi_pos.le
    have h : (2 * (τ * √Real.pi)) ^ 2 = 4 * τ ^ 2 * Real.pi := by rw [mul_pow, mul_pow, this]; ring
    rw [h]
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos (pow_pos hτ 2)]
  calc _ ≤ τ * Real.exp 2 * (2 * (τ * √Real.pi)) := by gcongr
    _ = _ := by ring

/-- The oscillating Gaussian integral is close to the Gaussian integral. -/
lemma edge_gauss {τ : ℝ} (hτ : 0 < τ) (h1 : τ ≤ 1) {a A : ℝ} (ha : |a| ≤ A) :
    ‖(∫ θ : ℝ, (Real.exp (-(θ ^ 2 / τ ^ 2)) : ℂ) * cexp (I * ((a * Real.sinh θ : ℝ) : ℂ))) -
        (G0 τ : ℂ)‖
      ≤ A * (2 * Real.exp 2 * τ * G0 τ) := by
  have i0 : Integrable fun θ : ℝ => (Real.exp (-(θ ^ 2 / τ ^ 2)) : ℂ) :=
      (integrable_gauss hτ).ofReal
  have hsc : Continuous fun θ : ℝ => cexp (I * ((a * Real.sinh θ : ℝ) : ℂ)) :=
    (continuous_const.mul (continuous_ofReal.comp (continuous_const.mul Real.continuous_sinh))).cexp
  have hn : ∀ θ : ℝ, ‖cexp (I * ((a * Real.sinh θ : ℝ) : ℂ))‖ = 1 := fun θ => by
    rw [mul_comm, norm_exp_ofReal_mul_I]
  have i1 : Integrable fun θ : ℝ => (Real.exp (-(θ ^ 2 / τ ^ 2)) : ℂ) *
      cexp (I * ((a * Real.sinh θ : ℝ) : ℂ)) :=
    i0.mul_bdd (c := 1) hsc.aestronglyMeasurable (Eventually.of_forall fun θ => (hn θ).le)
  have hA : 0 ≤ A := (abs_nonneg _).trans ha
  rw [G0, ← integral_complex_ofReal, ← integral_sub i1 i0]
  refine (norm_integral_le_of_norm_le (((integrable_exp_neg_mul_sq
    (by positivity : 0 < 1 / (2 * τ ^ 2))).const_mul (τ * Real.exp 2)).const_mul A)
    (Eventually.of_forall fun θ => ?_)).trans ?_
  · have e : (Real.exp (-(θ ^ 2 / τ ^ 2)) : ℂ) * cexp (I * ((a * Real.sinh θ : ℝ) : ℂ))
        - (Real.exp (-(θ ^ 2 / τ ^ 2)) : ℂ)
        = (Real.exp (-(θ ^ 2 / τ ^ 2)) : ℂ) *
            (cexp (I * ((a * Real.sinh θ : ℝ) : ℂ)) - 1) := by ring
    rw [e, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a * Real.sinh θ)
    rw [Real.norm_eq_abs, abs_mul] at h2
    have h3 := sinh_gauss hτ h1 θ
    calc _ ≤ Real.exp (-(θ ^ 2 / τ ^ 2)) * (A * |Real.sinh θ|) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) (Real.exp_pos _).le
          gcongr
      _ = A * (|Real.sinh θ| * Real.exp (-(θ ^ 2 / τ ^ 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hA
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (sinh_gauss_integral hτ) hA

lemma exists_tau {m d : ℝ} (hm : 0 < m) (hd : 0 < d) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ d * (2 * m) * (2 * Real.exp 2 * τ) ≤ 1 / 10 := by
  have hD : 0 < 40 * d * m * Real.exp 2 := by positivity
  refine ⟨min 1 (1 / (40 * d * m * Real.exp 2)), lt_min one_pos (by positivity), min_le_left _ _,
      ?_⟩
  have h := min_le_right 1 (1 / (40 * d * m * Real.exp 2))
  calc _ = 4 * d * m * Real.exp 2 * min 1 (1 / (40 * d * m * Real.exp 2)) := by ring
    _ ≤ 4 * d * m * Real.exp 2 * (1 / (40 * d * m * Real.exp 2)) := by gcongr
    _ = _ := by field_simp; norm_num

/-! ### The transverse integral -/

lemma mu_neg (m : ℝ) (k : ℝ × ℝ) : mu m (-k) = mu m k := by simp [mu]

lemma eta0_eq_zero {x : ℝ} (h : 1 / 2 ≤ |x - 1|) : eta0 x = 0 :=
  eta0.zero_of_le_dist (by simpa only [eta0, Real.dist_eq] using h)

lemma limM_neg {m : ℝ} (hm : 0 < m) (k : ℝ × ℝ) : limM m (-1) k = 0 := by
  have : 0 < m / mu m k := div_pos hm (hm.trans_le (mu_ge m k))
  rw [limM, eta0_eq_zero, mul_zero]
  rw [abs_of_neg (by linarith)]; linarith

lemma limM_nonneg {m : ℝ} (hm : 0 < m) (k : ℝ × ℝ) : 0 ≤ limM m 1 k := by
  have h1 : 0 < mu m k := hm.trans_le (mu_ge m k)
  have h2 := eta0.nonneg (x := 1 * (m / mu m k))
  unfold limM; positivity

lemma limM_le {m : ℝ} (hm : 0 < m) (k : ℝ × ℝ) : limM m 1 k ≤ 2 * Real.pi / m := by
  have h1 : 0 < mu m k := hm.trans_le (mu_ge m k)
  have h2 := eta0.nonneg (x := 1 * (m / mu m k))
  have h3 := eta0.le_one (x := 1 * (m / mu m k))
  have h4 := mu_ge m k
  have hp := Real.pi_pos
  unfold limM
  calc _ ≤ 2 * Real.pi / mu m k * 1 := by gcongr
    _ ≤ _ := by rw [mul_one]; gcongr

lemma limM_continuous {m : ℝ} (hm : 0 < m) : Continuous (limM m 1) := by
  have h : ∀ k, mu m k ≠ 0 := fun k => (hm.trans_le (mu_ge m k)).ne'
  exact (continuous_const.div (mu_continuous m) h).mul
    (eta0.continuous.comp (continuous_const.mul (continuous_const.div (mu_continuous m) h)))

/-- `M(k) ≠ 0` forces `μ < 2m`. -/
lemma mu_lt_of_limM {m : ℝ} (hm : 0 < m) {k : ℝ × ℝ} (h : limM m 1 k ≠ 0) : mu m k < 2 * m := by
  by_contra hc
  have h1 : 0 < mu m k := hm.trans_le (mu_ge m k)
  have h2 : m / mu m k ≤ 1 / 2 := by rw [div_le_div_iff₀ h1 two_pos]; linarith
  refine h ?_
  rw [limM, eta0_eq_zero, mul_zero]
  rw [abs_of_neg (by linarith)]; linarith

/-- `∫ |ẑ₀(k)|² M(k)² dk`. -/
noncomputable def I0 (m : ℝ) : ℝ := ∫ k, ‖zhat zeta0 k‖ ^ 2 * limM m 1 k ^ 2

lemma I0_integrable {m : ℝ} (hm : 0 < m) : Integrable fun k => ‖zhat zeta0 k‖ ^ 2 *
    limM m 1 k ^ 2 := by
  refine zhat_zeta0_sq_integrable.mul_bdd (c := (2 * Real.pi / m) ^ 2)
    ((limM_continuous hm).pow 2).aestronglyMeasurable (Eventually.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (limM_nonneg hm k) (limM_le hm k) 2

lemma I0_pos {m : ℝ} (hm : 0 < m) : 0 < I0 m := by
  refine integral_pos_of_integrable_nonneg_nonzero (x := (min 1 m, 0))
    ((zhat_zeta0_continuous.norm.pow 2).mul ((limM_continuous hm).pow 2)) (I0_integrable hm)
    (fun k => by positivity) ?_
  have ht : 0 < min 1 m := lt_min one_pos hm
  have h1 : 0 < ‖zhat zeta0 (min 1 m, 0)‖ := norm_pos_iff.mpr (zhat_zeta0_axis ht (min_le_left _ _))
  have hμ : 0 < mu m (min 1 m, 0) := hm.trans_le (mu_ge m _)
  have h2 : mu m (min 1 m, 0) < 2 * m := by
    rw [mu, Real.sqrt_lt' (by positivity)]
    have : min 1 m ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ ht.le (min_le_right _ _) 2
    simp only
    nlinarith
  have h3 : 0 < eta0 (1 * (m / mu m (min 1 m, 0))) := by
    refine eta0.pos_of_mem_ball ?_
    have a1 : 1 / 2 < m / mu m (min 1 m, 0) := by rw [div_lt_div_iff₀ two_pos hμ]; linarith
    have a2 : m / mu m (min 1 m, 0) ≤ 1 := (div_le_one hμ).mpr (mu_ge m _)
    simp only [eta0, Metric.mem_ball, Real.dist_eq, one_mul]
    rw [abs_lt]; constructor <;> linarith
  have h4 : 0 < limM m 1 (min 1 m, 0) := by unfold limM; positivity
  positivity

lemma I0_reflect (m : ℝ) : ∫ k, ‖zhat zeta0 (-k)‖ ^ 2 * limM m 1 k ^ 2 = I0 m := by
  rw [I0, ← integral_neg_eq_self]
  congr 1; ext k
  simp [limM, mu_neg]

end N16
