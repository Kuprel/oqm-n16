import N16.Field.Defs

/-!
# Coherent projections of Weyl modes and their CHSH value

For a one-mode Weyl family `W`, the operators `kop a b = π⁻¹ ∫ exp(-|ζ|²/2 + a ζ̄ - b ζ) W(ζ) d²ζ`
multiply like rank-one operators; `kop α ᾱ` is the projection onto a coherent state. Their vacuum
expectations are Gaussian integrals, which gives the CHSH value of the coherent-state observables.

Paper: Section 3.
-/

open scoped ComplexConjugate ContDiff InnerProductSpace
open VacuumBellSeparation Complex MeasureTheory Filter Topology

namespace N16

section Coherent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A family `W ζ = exp(ζ a* - ζ̄ a)` of Weyl operators of one mode. -/
structure WeylMode (W : ℂ → (H →L[ℂ] H)) : Prop where
  unitary : ∀ ζ, W ζ ∈ unitary (H →L[ℂ] H)
  mul : ∀ ζ w, W ζ * W w = cexp (I * (((ζ * conj w).im : ℝ) : ℂ)) • W (ζ + w)
  cont : ∀ ψ : H, Continuous fun ζ => W ζ ψ

/-- Vacuum expectation of a product of two coherent projections with real parameters. -/
noncomputable def phi2 (na nb : ℝ) (M : ℂ) (α β : ℝ) : ℝ :=
  Real.exp (-((1 + nb) * α ^ 2 + (1 + na) * β ^ 2 - 2 * α * β * M.re) /
    ((1 + na) * (1 + nb) - ‖M‖ ^ 2)) / ((1 + na) * (1 + nb) - ‖M‖ ^ 2)

/-- The CHSH value of the coherent-state observables. -/
noncomputable def chshForm (na nb nc : ℝ) (Mb Mc : ℂ) (α β : ℝ) : ℝ :=
  2 * (4 * phi2 na nb Mb α 0 - 2 * (Real.exp (-α ^ 2 / (1 + na)) / (1 + na)) - 2 / (1 + nb) + 1)
    + 4 / Real.sqrt (1 - Real.exp (-4 * β ^ 2)) * (phi2 na nc Mc α β - phi2 na nc Mc α (-β))

/-- The joint vacuum expectation of two gauge-invariant modes. -/
def JointGauss (Ω : H) (Wa Wb : ℂ → (H →L[ℂ] H)) (na nb : ℝ) (M : ℂ) : Prop :=
  ∀ ζ w : ℂ, ⟪Ω, Wa ζ (Wb w Ω)⟫_ℂ = cexp (((-(na + 1 / 2) * ‖ζ‖ ^ 2 - (nb + 1 / 2) * ‖w‖ ^ 2
    + 2 * (ζ * w * conj M).re : ℝ)) : ℂ)

namespace Coh

lemma gauss_split (b A B : ℂ) (x y : ℝ) :
    cexp (-b * ((⟨x, y⟩ : ℂ) * conj (⟨x, y⟩ : ℂ)) + A * ⟨x, y⟩ + B * conj (⟨x, y⟩ : ℂ)) =
      cexp (-b * (x : ℂ) ^ 2 + (A + B) * x + 0) *
        cexp (-b * (y : ℂ) ^ 2 + (I * (A - B)) * y + 0) := by
  rw [← Complex.exp_add]
  congr 1
  have h1 : (⟨x, y⟩ : ℂ) = x + y * I := Complex.mk_eq_add_mul_I x y
  have h2 : conj (⟨x, y⟩ : ℂ) = x - y * I := by
    rw [h1]; simp [sub_eq_add_neg]
  rw [h2, h1]
  linear_combination (b * (y : ℂ) ^ 2) * I_sq

/-- Integrability of a complex Gaussian on `ℂ`. -/
lemma gauss_integrable {b : ℝ} (hb : 0 < b) (A B : ℂ) :
    Integrable fun ζ : ℂ => cexp (-(b : ℂ) * (ζ * conj ζ) + A * ζ + B * conj ζ) := by
  have hb' : 0 < (b : ℂ).re := by simpa using hb
  have h := (integrable_cexp_quadratic hb' (A + B) 0).mul_prod
    (integrable_cexp_quadratic hb' (I * (A - B)) 0)
  rw [← volume_preserving_equiv_real_prod.symm.integrable_comp_emb
    measurableEquivRealProd.symm.measurableEmbedding]
  refine h.congr (Eventually.of_forall fun p => ?_)
  exact (gauss_split (b : ℂ) A B p.1 p.2).symm

/-- The Gaussian integral `∫ exp(-b|ζ|² + Aζ + Bζ̄) d²ζ = (π/b) exp(AB/b)`. -/
lemma gauss_integral {b : ℝ} (hb : 0 < b) (A B : ℂ) :
    ∫ ζ : ℂ, cexp (-(b : ℂ) * (ζ * conj ζ) + A * ζ + B * conj ζ) =
      (Real.pi / b : ℂ) * cexp (A * B / b) := by
  have hb' : (-(b : ℂ)).re < 0 := by simpa using hb
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [← volume_preserving_equiv_real_prod.symm.integral_comp
    measurableEquivRealProd.symm.measurableEmbedding]
  have : ∀ p : ℝ × ℝ, cexp (-(b : ℂ) * (measurableEquivRealProd.symm p *
      conj (measurableEquivRealProd.symm p)) + A * measurableEquivRealProd.symm p +
      B * conj (measurableEquivRealProd.symm p)) =
      (fun x : ℝ => cexp (-(b : ℂ) * (x : ℂ) ^ 2 + (A + B) * x + 0)) p.1 *
      (fun y : ℝ => cexp (-(b : ℂ) * (y : ℂ) ^ 2 + (I * (A - B)) * y + 0)) p.2 := fun p =>
    gauss_split (b : ℂ) A B p.1 p.2
  simp_rw [this]
  rw [Measure.volume_eq_prod, integral_prod_mul
    (fun x : ℝ => cexp (-(b : ℂ) * (x : ℂ) ^ 2 + (A + B) * x + 0))
    (fun y : ℝ => cexp (-(b : ℂ) * (y : ℂ) ^ 2 + (I * (A - B)) * y + 0)),
        integral_cexp_quadratic hb',
    integral_cexp_quadratic hb', neg_neg]
  have hs : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) = Real.pi / b :=
      by
    rw [← sq]
    convert! Complex.cpow_nat_inv_pow ((Real.pi : ℂ) / b) (two_ne_zero) using 3
    norm_num
  rw [mul_mul_mul_comm, hs, ← Complex.exp_add]
  congr 2
  field_simp
  linear_combination ((A - B) ^ 2) * I_sq


/-- A self-adjoint operator with `X³ = X` is a contraction. -/
lemma norm_le_one_of_cube {X : H →L[ℂ] H} (hX : IsSelfAdjoint X) (h3 : X * X * X = X) :
    ‖X‖ ≤ 1 := by
  have h1 : ‖X * X‖ = ‖X‖ * ‖X‖ := by
    conv_lhs => rw [← hX.star_eq]
    rw [hX.star_eq]
    nth_rewrite 1 [← hX.star_eq]
    exact CStarRing.norm_star_mul_self
  have hY : IsSelfAdjoint (X * X) := by
    rw [isSelfAdjoint_iff, star_mul, hX.star_eq]
  have h2 : ‖(X * X) * (X * X)‖ = ‖X * X‖ * ‖X * X‖ := by
    nth_rewrite 1 [← hY.star_eq]
    exact CStarRing.norm_star_mul_self
  have h4 : (X * X) * (X * X) = X * X := by rw [← mul_assoc, h3]
  rw [h4] at h2
  by_contra hc
  push Not at hc
  have : 1 < ‖X * X‖ := by rw [h1]; nlinarith
  nlinarith

/-- `2P - 1` is a self-adjoint contraction for a self-adjoint idempotent `P`. -/
lemma refl_props {P : H →L[ℂ] H} (hP : IsSelfAdjoint P) (h2 : P * P = P) :
    IsSelfAdjoint ((2 : ℂ) • P - 1) ∧ ‖(2 : ℂ) • P - 1‖ ≤ 1 := by
  have hs : IsSelfAdjoint ((2 : ℂ) • P - 1) := by
    rw [isSelfAdjoint_iff, star_sub, star_smul, hP.star_eq, star_one]
    simp
  refine ⟨hs, norm_le_one_of_cube hs ?_⟩
  have : ((2 : ℂ) • P - 1) * ((2 : ℂ) • P - 1) = 1 := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h2, one_mul, mul_one]
    module
  rw [this, one_mul]

/-- The normalized difference of two projections with `PQP = cP`, `QPQ = cQ` is a contraction. -/
lemma diff_props {P Q : H →L[ℂ] H} (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q)
    (hP2 : P * P = P) (hQ2 : Q * Q = Q) {c s : ℝ} (hs : 0 < s) (hsc : s ^ 2 = 1 - c)
    (hPQP : P * Q * P = (c : ℂ) • P) (hQPQ : Q * P * Q = (c : ℂ) • Q) :
    IsSelfAdjoint (((s⁻¹ : ℝ) : ℂ) • (P - Q)) ∧ ‖((s⁻¹ : ℝ) : ℂ) • (P - Q)‖ ≤ 1 := by
  have hsa : IsSelfAdjoint (((s⁻¹ : ℝ) : ℂ) • (P - Q)) := by
    rw [isSelfAdjoint_iff, star_smul, star_sub, hP.star_eq, hQ.star_eq]
    simp
  refine ⟨hsa, norm_le_one_of_cube hsa ?_⟩
  have h3 : (P - Q) * (P - Q) * (P - Q) = ((1 - c : ℝ) : ℂ) • (P - Q) := by
    have e1 : (P - Q) * (P - Q) * (P - Q) = P * P * P - P * P * Q - P * Q * P + P * (Q * Q)
        - Q * (P * P) + Q * P * Q + Q * Q * P - Q * Q * Q := by noncomm_ring
    rw [e1, hPQP, hQPQ]
    simp only [hP2, hQ2]
    push_cast
    module
  simp only [smul_mul_assoc, mul_smul_comm, h3, smul_smul]
  rw [← hsc]
  congr 1
  push_cast
  have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp

variable {W : ℂ → (H →L[ℂ] H)}

/-- The Gaussian weight `exp(-|ζ|²/2 + a ζ̄ - b ζ)`. -/
noncomputable def wt (a b ζ : ℂ) : ℂ :=
  cexp (-((1 / 2 : ℝ) : ℂ) * (ζ * conj ζ) + (-b) * ζ + a * conj ζ)

lemma wt_integrable (a b : ℂ) : Integrable (wt a b) := gauss_integrable (by norm_num) _ _

lemma wt_continuous (a b : ℂ) : Continuous (wt a b) := by
  unfold wt; fun_prop

lemma norm_apply (h : WeylMode W) (ζ : ℂ) (ψ : H) : ‖W ζ ψ‖ = ‖ψ‖ := by
  have := ContinuousLinearMap.norm_map_of_mem_unitary (h.unitary ζ) ψ
  exact this

lemma integrable_wt_smul (h : WeylMode W) (a b : ℂ) (ψ : H) :
    Integrable fun ζ => wt a b ζ • W ζ ψ := by
  refine Integrable.mono' ((wt_integrable a b).norm.mul_const ‖ψ‖)
    ((wt_continuous a b).smul (h.cont ψ)).aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
  rw [norm_smul, norm_apply h]

/-- The operator `π⁻¹ ∫ exp(-|ζ|²/2 + a ζ̄ - b ζ) W(ζ) d²ζ`. -/
noncomputable def kop (h : WeylMode W) (a b : ℂ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun ψ => (Real.pi : ℂ)⁻¹ • ∫ ζ, wt a b ζ • W ζ ψ
      map_add' := fun ψ φ => by
        simp only [map_add, smul_add]
        rw [integral_add (integrable_wt_smul h a b ψ) (integrable_wt_smul h a b φ), smul_add]
      map_smul' := fun c ψ => by
        simp only [map_smul, RingHom.id_apply]
        simp_rw [smul_comm _ c]
        rw [integral_smul, smul_comm] }
    (Real.pi⁻¹ * ∫ ζ, ‖wt a b ζ‖) (fun ψ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_smul, mul_assoc, ← integral_mul_const]
      have e : ‖(Real.pi : ℂ)⁻¹‖ = Real.pi⁻¹ := by
        rw [norm_inv, Complex.norm_of_nonneg Real.pi_pos.le]
      rw [e]
      gcongr
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      congr 1; ext ζ; rw [norm_smul, norm_apply h])

lemma kop_apply (h : WeylMode W) (a b : ℂ) (ψ : H) :
    kop h a b ψ = (Real.pi : ℂ)⁻¹ • ∫ ζ, wt a b ζ • W ζ ψ := rfl

/-- `kop` lies in every von Neumann algebra containing the Weyl operators. -/
lemma kop_mem (h : WeylMode W) (a b : ℂ) (𝔄 : VonNeumannAlgebra H) (hA : ∀ ζ, W ζ ∈ 𝔄) :
    kop h a b ∈ 𝔄 := by
  rw [← VonNeumannAlgebra.commutant_commutant 𝔄, VonNeumannAlgebra.mem_commutant_iff]
  intro g hg
  rw [VonNeumannAlgebra.mem_commutant_iff] at hg
  ext ψ
  rw [mul_apply_eq_comp, mul_apply_eq_comp, kop_apply, kop_apply,
    map_smul, ← ContinuousLinearMap.integral_comp_comm g (integrable_wt_smul h a b ψ)]
  congr 2
  ext ζ
  rw [map_smul]
  congr 1
  exact (DFunLike.congr_fun (hg (W ζ) (hA ζ)) ψ).symm

lemma W_zero (h : WeylMode W) : W 0 = 1 := by
  have h1 : W 0 * W 0 = W 0 := by
    have := h.mul 0 0
    simpa using this
  calc W 0 = (star (W 0) * W 0) * W 0 := by
        rw [Unitary.star_mul_self_of_mem (h.unitary 0), one_mul]
    _ = star (W 0) * (W 0 * W 0) := by rw [mul_assoc]
    _ = 1 := by rw [h1, Unitary.star_mul_self_of_mem (h.unitary 0)]

lemma star_W (h : WeylMode W) (ζ : ℂ) : star (W ζ) = W (-ζ) := by
  have h1 : W ζ * W (-ζ) = 1 := by
    have := h.mul ζ (-ζ)
    rw [add_neg_cancel, W_zero h] at this
    rw [this, map_neg, mul_neg, mul_conj, ← ofReal_neg, ofReal_im]
    simp
  calc star (W ζ) = star (W ζ) * (W ζ * W (-ζ)) := by rw [h1, mul_one]
    _ = W (-ζ) := by rw [← mul_assoc, Unitary.star_mul_self_of_mem (h.unitary ζ), one_mul]

lemma conj_wt (a b ζ : ℂ) : conj (wt a b ζ) = wt (conj b) (conj a) (-ζ) := by
  unfold wt
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_add, map_mul, map_neg, conj_ofReal, conj_conj]
  ring

/-- The adjoint of `kop a b` is `kop b̄ ā`. -/
lemma star_kop (h : WeylMode W) (a b : ℂ) : star (kop h a b) = kop h (conj b) (conj a) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro φ ψ
  rw [kop_apply, kop_apply, inner_smul_left, inner_smul_right, map_inv₀, conj_ofReal]
  congr 1
  rw [← integral_neg_eq_self]
  rw [← integral_inner (integrable_wt_smul h a b ψ) φ]
  have h2 : Integrable fun ζ => wt (conj b) (conj a) (-ζ) • W (-ζ) φ :=
    (integrable_wt_smul h (conj b) (conj a) φ).comp_neg
  rw [← inner_conj_symm, ← integral_inner h2 ψ, ← integral_conj]
  congr 1
  ext ζ
  rw [inner_conj_symm, inner_smul_left, inner_smul_right, ← conj_wt, conj_conj, ← star_W h,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

lemma W_comp (h : WeylMode W) (ζ u : ℂ) (ψ : H) :
    W ζ (W (u - ζ) ψ) = cexp ((ζ * conj u - conj ζ * u) / 2) • W u ψ := by
  have h1 := DFunLike.congr_fun (h.mul ζ (u - ζ)) ψ
  rw [mul_apply_eq_comp, add_sub_cancel] at h1
  rw [h1, _root_.smul_apply]
  congr 2
  have h2 := Complex.sub_conj (ζ * conj (u - ζ))
  have h3 : (ζ * conj u - conj ζ * u) = ζ * conj (u - ζ) - conj (ζ * conj (u - ζ)) := by
    simp only [map_mul, map_sub, conj_conj]; ring
  rw [h3, h2]
  push_cast
  ring

/-- The integrand of the product of two `kop`s. -/
noncomputable def ker2 (a b c d ζ u : ℂ) : ℂ :=
  wt a b ζ * (wt c d (u - ζ) * cexp ((ζ * conj u - conj ζ * u) / 2))

lemma ker2_eq (a b c d ζ u : ℂ) : ker2 a b c d ζ u =
    (cexp (-((1 / 2 : ℝ) : ℂ) * (u * conj u) + (-d) * u + c * conj u)) *
    cexp (-((1 : ℝ) : ℂ) * (ζ * conj ζ) + (conj u - b + d) * ζ + (a - c) * conj ζ) := by
  unfold ker2 wt
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_sub]
  push_cast
  ring

lemma ker2_integral (a b c d u : ℂ) : ∫ ζ, ker2 a b c d ζ u =
    Real.pi * (cexp ((d - b) * (a - c)) * wt a d u) := by
  simp_rw [ker2_eq]
  rw [integral_const_mul, gauss_integral one_pos, ofReal_one, div_one, div_one, mul_left_comm]
  congr 1
  unfold wt
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

lemma norm_phase (ζ u : ℂ) : ‖cexp ((ζ * conj u - conj ζ * u) / 2)‖ = 1 := by
  rw [Complex.norm_exp]
  have : ((ζ * conj u - conj ζ * u) / 2).re = 0 := by
    simp only [Complex.div_ofNat_re, sub_re, mul_re, conj_re, conj_im]; ring
  rw [this, Real.exp_zero]

lemma ker2_integrable (h : WeylMode W) (a b c d : ℂ) (ψ : H) :
    Integrable (Function.uncurry fun ζ u => ker2 a b c d ζ u • W u ψ)
      ((volume : Measure ℂ).prod volume) := by
  have h1 := (((wt_integrable a b).norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
    (wt_integrable c d).norm).swap).mul_const ‖ψ‖
  refine Integrable.mono' h1 (Continuous.aestronglyMeasurable ?_)
    (Eventually.of_forall fun p => le_of_eq ?_)
  · have := h.cont ψ
    have h2 := wt_continuous a b
    have h3 := wt_continuous c d
    unfold ker2 Function.uncurry
    fun_prop
  · simp only [Function.uncurry, Function.comp, Prod.fst_swap, Prod.snd_swap,
      ContinuousLinearMap.mul_apply']
    rw [norm_smul, norm_apply h, ker2, norm_mul, norm_mul, norm_phase, mul_one]

/-- The operators `kop a b` multiply like the rank-one operators `|a⟩⟨b̄|`. -/
lemma kop_mul (h : WeylMode W) (a b c d : ℂ) :
    kop h a b * kop h c d = cexp ((d - b) * (a - c)) • kop h a d := by
  ext ψ
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : ∀ ζ, wt a b ζ • W ζ (kop h c d ψ) =
      (Real.pi : ℂ)⁻¹ • ∫ u, ker2 a b c d ζ u • W u ψ := by
    intro ζ
    rw [kop_apply, map_smul, smul_comm,
      ← ContinuousLinearMap.integral_comp_comm _ (integrable_wt_smul h c d ψ),
      ← integral_sub_right_eq_self _ ζ, ← integral_smul]
    congr 2
    ext u
    rw [map_smul, W_comp h, smul_smul, smul_smul, ker2, mul_assoc]
  rw [mul_apply_eq_comp, kop_apply]
  simp_rw [h1]
  rw [integral_smul, integral_integral_swap (ker2_integrable h a b c d ψ)]
  simp_rw [integral_smul_const, ker2_integral, ← smul_smul]
  rw [integral_smul, integral_smul, _root_.smul_apply, kop_apply,
    inv_smul_smul₀ hpi, smul_comm]

lemma kop_idem (h : WeylMode W) (a b : ℂ) : kop h a b * kop h a b = kop h a b := by
  rw [kop_mul, sub_self b, zero_mul, Complex.exp_zero, one_smul]

lemma kop_triple (h : WeylMode W) (a b : ℂ) :
    kop h a a * kop h b b * kop h a a = cexp (-(a - b) ^ 2) • kop h a a := by
  rw [kop_mul, smul_mul_assoc, kop_mul, sub_self a, mul_zero, Complex.exp_zero, one_smul]
  congr 2
  ring

lemma kop_selfAdjoint (h : WeylMode W) (t : ℝ) : IsSelfAdjoint (kop h (t : ℂ) (t : ℂ)) := by
  rw [isSelfAdjoint_iff, star_kop, conj_ofReal]

lemma normSq_cast (ζ : ℂ) : ((‖ζ‖ : ℝ) : ℂ) ^ 2 = ζ * conj ζ := (mul_conj' ζ).symm

lemma joint_exp (na nb : ℝ) (M ζ w : ℂ) :
    (((-(na + 1 / 2) * ‖ζ‖ ^ 2 - (nb + 1 / 2) * ‖w‖ ^ 2 + 2 * (ζ * w * conj M).re : ℝ)) : ℂ) =
      -((na : ℂ) + 1 / 2) * (ζ * conj ζ) - ((nb : ℂ) + 1 / 2) * (w * conj w) + ζ * w * conj M +
        conj ζ * conj w * M := by
  have h : ((2 * (ζ * w * conj M).re : ℝ) : ℂ) = ζ * w * conj M + conj ζ * conj w * M := by
    rw [← Complex.add_conj]
    simp only [map_mul, conj_conj]
  rw [ofReal_add, h, ← normSq_cast, ← normSq_cast]
  push_cast
  ring

/-- Vacuum expectation of `kop a b` in a gauge-invariant Gaussian state. -/
lemma vac_single {W : ℂ → (H →L[ℂ] H)} (h : WeylMode W) (Ω : H) {n : ℝ} (hn : 0 ≤ n)
    (hv : ∀ ζ, ⟪Ω, W ζ Ω⟫_ℂ = cexp (-((n : ℂ) + 1 / 2) * (ζ * conj ζ))) (a b : ℂ) :
    ⟪Ω, kop h a b Ω⟫_ℂ = cexp (-(a * b) / (1 + n)) / (1 + n) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : (0 : ℝ) < 1 + n := by linarith
  have h1' : (1 + n : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  rw [kop_apply, inner_smul_right, ← integral_inner (integrable_wt_smul h a b Ω) Ω]
  have h2 : ∀ ζ, ⟪Ω, wt a b ζ • W ζ Ω⟫_ℂ =
      cexp (-((1 + n : ℝ) : ℂ) * (ζ * conj ζ) + (-b) * ζ + a * conj ζ) := by
    intro ζ
    rw [inner_smul_right, hv, wt, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h2]
  rw [gauss_integral h1]
  push_cast
  rw [show -b * a = -(a * b) by ring]
  field_simp

/-- Vacuum expectation of a product of `kop`s of two modes. -/
lemma vac_pair {Wa Wb : ℂ → (H →L[ℂ] H)} (ha : WeylMode Wa) (hb : WeylMode Wb) (Ω : H)
    {na nb : ℝ} {M : ℂ} (hnb : 0 ≤ nb) (hM : ‖M‖ ^ 2 < (1 + na) * (1 + nb))
    (hv : JointGauss Ω Wa Wb na nb M) (α β : ℝ) :
    ⟪Ω, kop ha α α (kop hb β β Ω)⟫_ℂ = ((phi2 na nb M α β : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : (0 : ℝ) < 1 + nb := by linarith
  have h1' : (1 + nb : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have hΔ : 0 < (1 + na) * (1 + nb) - ‖M‖ ^ 2 := by linarith
  have h3 : 0 < ((1 + na) * (1 + nb) - ‖M‖ ^ 2) / (1 + nb) := div_pos hΔ h1
  have hΔ' : ((1 + na) * (1 + nb) - M * conj M : ℂ) ≠ 0 := by
    have := hΔ.ne'
    rw [← normSq_cast]
    exact_mod_cast this
  have h2 : ∀ ζ, ⟪Ω, wt α α ζ • Wa ζ (kop hb β β Ω)⟫_ℂ =
      cexp (-(β * β : ℂ) / (1 + nb)) / (1 + nb) *
      cexp (-((((1 + na) * (1 + nb) - ‖M‖ ^ 2) / (1 + nb) : ℝ) : ℂ) * (ζ * conj ζ) +
        (β * conj M / (1 + nb) - α) * ζ + (α - β * M / (1 + nb)) * conj ζ) := by
    intro ζ
    rw [inner_smul_right, kop_apply, map_smul, inner_smul_right,
      ← ContinuousLinearMap.integral_comp_comm _ (integrable_wt_smul hb β β Ω),
      ← integral_inner ((Wa ζ).integrable_comp (integrable_wt_smul hb β β Ω)) Ω]
    have h4 : ∀ w, ⟪Ω, Wa ζ (wt β β w • Wb w Ω)⟫_ℂ =
        cexp (-((na : ℂ) + 1 / 2) * (ζ * conj ζ)) *
        cexp (-((1 + nb : ℝ) : ℂ) * (w * conj w) + (ζ * conj M - β) * w +
          (conj ζ * M + β) * conj w) := by
      intro w
      rw [map_smul, inner_smul_right, hv, joint_exp, wt, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [h4]
    rw [integral_const_mul, gauss_integral h1, wt]
    have h5 : ∀ x y z u v : ℂ, x * ((Real.pi : ℂ)⁻¹ * (y * (Real.pi / u * z))) = (x * y * z) / u :=
        by
      intro x y z u v
      field_simp
    rw [h5 _ _ _ _ 0, div_mul_eq_mul_div, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    push_cast
    congr 2
    rw [normSq_cast]
    field_simp
    ring
  rw [kop_apply, inner_smul_right, ← integral_inner (integrable_wt_smul ha α α _) Ω]
  simp_rw [h2]
  rw [integral_const_mul, gauss_integral h3, phi2]
  have hre : (M.re : ℂ) = (M + conj M) / 2 := by rw [Complex.add_conj]; push_cast; ring
  push_cast
  rw [normSq_cast, hre]
  have h6 : ∀ x y : ℂ, (Real.pi : ℂ)⁻¹ * (x / (1 + nb) * (Real.pi /
      (((1 + na) * (1 + nb) - M * conj M) / (1 + nb)) * y)) =
      x * y / ((1 + na) * (1 + nb) - M * conj M) := by
    intro x y
    field_simp
  rw [h6, ← Complex.exp_add]
  congr 2
  generalize hD : (1 + na : ℂ) * (1 + nb) - M * conj M = D at hΔ' ⊢
  field_simp
  rw [← hD]
  ring

lemma joint_left {Ω : H} {Wa Wb : ℂ → (H →L[ℂ] H)} (hb : WeylMode Wb) {na nb : ℝ} {M : ℂ}
    (hv : JointGauss Ω Wa Wb na nb M) (ζ : ℂ) :
    ⟪Ω, Wa ζ Ω⟫_ℂ = cexp (-((na : ℂ) + 1 / 2) * (ζ * conj ζ)) := by
  have h := hv ζ 0
  rw [W_zero hb, one_apply_eq_self, joint_exp] at h
  simpa using h

lemma joint_right {Ω : H} {Wa Wb : ℂ → (H →L[ℂ] H)} (ha : WeylMode Wa) {na nb : ℝ} {M : ℂ}
    (hv : JointGauss Ω Wa Wb na nb M) (w : ℂ) :
    ⟪Ω, Wb w Ω⟫_ℂ = cexp (-((nb : ℂ) + 1 / 2) * (w * conj w)) := by
  have h := hv 0 w
  rw [W_zero ha, one_apply_eq_self, joint_exp] at h
  rw [h]
  congr 1
  simp only [zero_mul, mul_zero, map_zero, add_zero, zero_sub]
  ring

lemma phi2_neg (na nb : ℝ) (M : ℂ) (α β : ℝ) : phi2 na nb M (-α) β = phi2 na nb M α (-β) := by
  unfold phi2
  congr 3
  ring

omit [CompleteSpace H] in
/-- Expansion of the CHSH expectation value into expectation values of the projections. -/
lemma chsh_expand (Ω : H) (hΩ : ‖Ω‖ = 1) (P P' Q R R' : H →L[ℂ] H) (s : ℂ) :
    ⟪Ω, (((2 : ℂ) • P - 1) * (((2 : ℂ) • Q - 1) + s • (R - R')) +
      ((2 : ℂ) • P' - 1) * (((2 : ℂ) • Q - 1) - s • (R - R'))) Ω⟫_ℂ =
    4 * ⟪Ω, P (Q Ω)⟫_ℂ + 4 * ⟪Ω, P' (Q Ω)⟫_ℂ - 2 * ⟪Ω, P Ω⟫_ℂ - 2 * ⟪Ω, P' Ω⟫_ℂ
      - 4 * ⟪Ω, Q Ω⟫_ℂ + 2 + 2 * s * (⟪Ω, P (R Ω)⟫_ℂ - ⟪Ω, P (R' Ω)⟫_ℂ
      - ⟪Ω, P' (R Ω)⟫_ℂ + ⟪Ω, P' (R' Ω)⟫_ℂ) := by
  have h1 : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ]; simp
  simp only [add_apply, sub_apply, smul_apply, mul_apply_eq_comp, one_apply_eq_self, map_add,
    map_sub, map_smul, inner_add_right, inner_sub_right, inner_smul_right, h1]
  ring

end Coh

open Coh in
/-- The CHSH value of the coherent-state observables of three Weyl modes. -/
theorem chsh_of_modes {Wa Wb Wc : ℂ → (H →L[ℂ] H)} (ha : WeylMode Wa) (hb : WeylMode Wb)
    (hc : WeylMode Wc) (Ω : H) (hΩ : ‖Ω‖ = 1) (𝔄 𝔅 : VonNeumannAlgebra H)
    (hA : ∀ ζ, Wa ζ ∈ 𝔄) (hB : ∀ ζ, Wb ζ ∈ 𝔅) (hC : ∀ ζ, Wc ζ ∈ 𝔅)
    {na nb nc : ℝ} {Mb Mc : ℂ} (hna : 0 ≤ na) (hnb : 0 ≤ nb) (hnc : 0 ≤ nc)
    (hMb : ‖Mb‖ ^ 2 < (1 + na) * (1 + nb)) (hMc : ‖Mc‖ ^ 2 < (1 + na) * (1 + nc))
    (hab : JointGauss Ω Wa Wb na nb Mb) (hac : JointGauss Ω Wa Wc na nc Mc)
    (α β : ℝ) (hβ : 0 < β) :
    ∃ A₀ A₁ B₀ B₁ : H →L[ℂ] H, A₀ ∈ 𝔄 ∧ A₁ ∈ 𝔄 ∧ B₀ ∈ 𝔅 ∧ B₁ ∈ 𝔅 ∧
      IsSelfAdjoint A₀ ∧ IsSelfAdjoint A₁ ∧ IsSelfAdjoint B₀ ∧ IsSelfAdjoint B₁ ∧
      ‖A₀‖ ≤ 1 ∧ ‖A₁‖ ≤ 1 ∧ ‖B₀‖ ≤ 1 ∧ ‖B₁‖ ≤ 1 ∧
      ⟪Ω, (A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)) Ω⟫_ℂ = ((chshForm na nb nc Mb Mc α β : ℝ) : ℂ) := by
  have hsc : 0 < 1 - Real.exp (-4 * β ^ 2) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    nlinarith [sq_pos_of_pos hβ]
  have hs : 0 < √(1 - Real.exp (-4 * β ^ 2)) := Real.sqrt_pos.mpr hsc
  have mem2 : ∀ (𝔐 : VonNeumannAlgebra H) (P : H →L[ℂ] H), P ∈ 𝔐 → (2 : ℂ) • P - 1 ∈ 𝔐 :=
    fun 𝔐 P hP => sub_mem (𝔐.toStarSubalgebra.smul_mem hP 2) (one_mem 𝔐.toStarSubalgebra)
  have tr : ∀ t : ℝ, t ^ 2 = β ^ 2 → kop hc (t : ℂ) (t : ℂ) * kop hc ((-t : ℝ) : ℂ) ((-t : ℝ) : ℂ) *
      kop hc (t : ℂ) (t : ℂ) = ((Real.exp (-4 * β ^ 2) : ℝ) : ℂ) • kop hc (t : ℂ) (t : ℂ) := by
    intro t ht
    rw [kop_triple, ← ht]
    push_cast
    congr 2
    ring
  have t1 := tr β rfl
  have t2 := tr (-β) (by ring)
  rw [neg_neg] at t2
  have rA := fun t : ℝ => refl_props (kop_selfAdjoint ha t) (kop_idem ha t t)
  have rB := refl_props (kop_selfAdjoint hb 0) (kop_idem hb (0 : ℝ) (0 : ℝ))
  have rC := diff_props (kop_selfAdjoint hc β) (kop_selfAdjoint hc (-β)) (kop_idem hc _ _)
    (kop_idem hc _ _) hs (Real.sq_sqrt hsc.le) t1 t2
  refine ⟨_, _, _, _, mem2 𝔄 _ (kop_mem ha α α 𝔄 hA),
    mem2 𝔄 _ (kop_mem ha ((-α : ℝ) : ℂ) ((-α : ℝ) : ℂ) 𝔄 hA),
    mem2 𝔅 _ (kop_mem hb (0 : ℝ) (0 : ℝ) 𝔅 hB),
    𝔅.toStarSubalgebra.smul_mem (sub_mem (kop_mem hc β β 𝔅 hC)
      (kop_mem hc ((-β : ℝ) : ℂ) ((-β : ℝ) : ℂ) 𝔅 hC)) _,
    (rA α).1, (rA (-α)).1, rB.1, rC.1, (rA α).2, (rA (-α)).2, rB.2, rC.2, ?_⟩
  have va := vac_single ha Ω hna (joint_left hb hab)
  have vb := vac_single hb Ω hnb (joint_right ha hab)
  have pb := vac_pair ha hb Ω hnb hMb hab
  have pc := vac_pair ha hc Ω hnc hMc hac
  rw [chsh_expand Ω hΩ, va, va, vb, pb, pb, pc, pc, pc, pc, phi2_neg, phi2_neg, phi2_neg, neg_neg,
    neg_zero, chshForm]
  push_cast
  have e1 : -(-(α : ℂ) * -α) = -α ^ 2 := by ring
  have e2 : -((α : ℂ) * α) = -α ^ 2 := by ring
  rw [e1, e2, mul_zero, neg_zero, zero_div, Complex.exp_zero]
  ring

end Coherent
end N16
