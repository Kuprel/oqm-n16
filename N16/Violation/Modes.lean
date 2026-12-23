import N16.Violation.CoherentStates
import N16.Field.OneParticle

/-!
# From complex test functions to Weyl modes

A complex test function `F` with `⟨F̄, F⟩ = 0` and `⟨F, F⟩ <
    ⟨F̄, F̄⟩` gives a family of Weyl operators
of one mode, and two such modes have a Gaussian joint vacuum expectation.

Paper: Section 2.
-/

open scoped ComplexConjugate InnerProductSpace
open VacuumBellSeparation Complex Filter Topology

namespace N16

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The real test function `(2/√C)(y F₁ - x F₂)` belonging to `ζ = x + iy`. -/
noncomputable def modeFn (F : CTest) (C : ℝ) (ζ : ℂ) : RealTestFunction :=
  rsmul (2 / Real.sqrt C) (rsmul ζ.im F.1 + rsmul (-ζ.re) F.2)

lemma add_val (F G : RealTestFunction) : (F + G).1 = F.1 + G.1 := rfl
lemma rsmul_val (c : ℝ) (F : RealTestFunction) : (rsmul c F).1 = fun x => c * F.1 x := rfl

lemma modeFn_add (F : CTest) (C : ℝ) (ζ w : ℂ) :
    modeFn F C ζ + modeFn F C w = modeFn F C (ζ + w) := by
  refine Subtype.ext (funext fun x => ?_)
  simp only [modeFn, add_val, rsmul_val, Pi.add_apply, Complex.add_re, Complex.add_im]
  ring

/-- The Weyl operators of the mode of `F`. -/
noncomputable def modeOp {m : ℝ} (V : FreeFieldVacuum m H) (F : CTest) (C : ℝ) (ζ : ℂ) :
    H →L[ℂ] H := V.weyl (modeFn F C ζ)

lemma subset_generatedVNA {S : Set (H →L[ℂ] H)} {T : H →L[ℂ] H} (hT : T ∈ S) :
    T ∈ generatedVNA S := by
  rw [generatedVNA, VonNeumannAlgebra.mem_commutant_iff]
  intro g hg
  have hg' : g ∈ StarSubalgebra.centralizer ℂ S := hg
  rw [StarSubalgebra.mem_centralizer_iff] at hg'
  exact (hg' T hT).1.symm

lemma tsupport_modeFn {F : CTest} {O : Set Spacetime} (h1 : tsupport F.1.1 ⊆ O)
    (h2 : tsupport F.2.1 ⊆ O) (C : ℝ) (ζ : ℂ) : tsupport (modeFn F C ζ).1 ⊆ O := by
  have hs : ∀ (c : ℝ) (G : RealTestFunction), tsupport (rsmul c G).1 ⊆ tsupport G.1 := fun c G =>
    closure_mono fun x hx => by
      simp only [rsmul_val, Function.mem_support] at hx ⊢
      exact right_ne_zero_of_mul hx
  refine (hs _ _).trans ?_
  rw [add_val]
  refine (tsupport_add _ _).trans (Set.union_subset ((hs _ _).trans h1) ((hs _ _).trans h2))

lemma modeOp_mem {m : ℝ} (V : FreeFieldVacuum m H) {F : CTest} {O : Set Spacetime}
    (h1 : tsupport F.1.1 ⊆ O) (h2 : tsupport F.2.1 ⊆ O) (C : ℝ) (ζ : ℂ) :
    modeOp V F C ζ ∈ localAlgebra V O :=
  subset_generatedVNA ⟨modeFn F C ζ, tsupport_modeFn h1 h2 C ζ, rfl⟩

section OneParticle
variable {m : ℝ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {κ : RealTestFunction → K}

/-- The one-particle vector of a complex test function. -/
def cvec (κ : RealTestFunction → K) (F : CTest) : K := κ F.1 + I • κ F.2

lemma ctInner_eq (hκ : ∀ F G, ⟪κ F, κ G⟫_ℂ = oneParticleInner m F G) (F F' : CTest) :
    ctInner m F F' = ⟪cvec κ F, cvec κ F'⟫_ℂ := by
  simp only [cvec, ctInner, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hκ,
    conj_I]
  linear_combination (oneParticleInner m F.2 F'.2) * I_mul_I

lemma cvec_bar (hs : ∀ (c : ℝ) F, κ (rsmul c F) = (c : ℂ) • κ F) (F : CTest) :
    cvec κ F.bar = κ F.1 - I • κ F.2 := by
  simp [cvec, CTest.bar, hs, sub_eq_add_neg]

lemma kappa_modeFn (ha : ∀ F G, κ (F + G) = κ F + κ G)
    (hs : ∀ (c : ℝ) F, κ (rsmul c F) = (c : ℂ) • κ F) (F : CTest) (C : ℝ) (ζ : ℂ) :
    κ (modeFn F C ζ) = (I / (Real.sqrt C : ℂ)) • (conj ζ • cvec κ F - ζ • cvec κ F.bar) := by
  rw [cvec_bar hs]
  simp only [modeFn, ha, hs, cvec]
  have e : ζ = ζ.re + ζ.im * I := (re_add_im ζ).symm
  have e' : conj ζ = ζ.re - ζ.im * I := by
    apply Complex.ext <;> simp
  rw [e']
  conv_rhs => rw [e]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  push_cast
  match_scalars
  · linear_combination (2 * (ζ.im : ℂ) / (Real.sqrt C : ℂ)) * I_mul_I
  · linear_combination (-2 * (ζ.re : ℂ) / (Real.sqrt C : ℂ)) * I_mul_I

lemma inner_modeFn (F F' : CTest) (C C' : ℝ) (ζ w : ℂ) :
    ⟪(I / (Real.sqrt C : ℂ)) • (conj ζ • cvec κ F - ζ • cvec κ F.bar),
      (I / (Real.sqrt C' : ℂ)) • (conj w • cvec κ F' - w • cvec κ F'.bar)⟫_ℂ
    = 1 / ((Real.sqrt C : ℂ) * (Real.sqrt C' : ℂ)) *
      (ζ * conj w * ⟪cvec κ F, cvec κ F'⟫_ℂ - ζ * w * ⟪cvec κ F, cvec κ F'.bar⟫_ℂ
        - conj ζ * conj w * ⟪cvec κ F.bar, cvec κ F'⟫_ℂ
        + conj ζ * w * ⟪cvec κ F.bar, cvec κ F'.bar⟫_ℂ) := by
  simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, map_div₀, conj_I,
    conj_ofReal, conj_conj]
  have h : (-I / (Real.sqrt C : ℂ)) * (I / (Real.sqrt C' : ℂ))
      = 1 / ((Real.sqrt C : ℂ) * (Real.sqrt C' : ℂ)) := by
    rw [div_mul_div_comm]; congr 1; simp
  rw [← h]; ring

end OneParticle

/-- `F` is a gauge-invariant mode: `⟨F,F⟩ = p`, `⟨F̄,F̄⟩ = q`, `⟨F̄,F⟩ = 0` and `p < q`. -/
structure GaugeMode (m : ℝ) (F : CTest) (p q : ℝ) : Prop where
  pp : ctInner m F F = p
  qq : ctInner m F.bar F.bar = q
  pq : ctInner m F.bar F = 0
  lt : p < q

lemma inner_modeFn_self {m : ℝ} (hm : 0 < m) {F : CTest} {p q : ℝ} (h : GaugeMode m F p q)
    (ζ w : ℂ) : oneParticleInner m (modeFn F (q - p) ζ) (modeFn F (q - p) w)
      = (ζ * conj w * p + conj ζ * w * q) / ((q - p : ℝ) : ℂ) := by
  obtain ⟨K, _, _, κ, ha, hs, hκ⟩ := oneParticle_map hm
  rw [← hκ, kappa_modeFn ha hs, kappa_modeFn ha hs, inner_modeFn, ← ctInner_eq hκ, ← ctInner_eq hκ,
    ← ctInner_eq hκ, ← ctInner_eq hκ, h.pp, h.qq, h.pq]
  have h0 : ctInner m F F.bar = 0 := by
    rw [ctInner_eq hκ, ← inner_conj_symm, ← ctInner_eq hκ, h.pq, map_zero]
  have hC : (Real.sqrt (q - p) : ℂ) * (Real.sqrt (q - p) : ℂ) = ((q - p : ℝ) : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr h.lt.le)]
  rw [h0, hC]
  ring

lemma GaugeMode.nonneg {m : ℝ} (hm : 0 < m) {F : CTest} {p q : ℝ} (h : GaugeMode m F p q) :
    0 ≤ p := by
  obtain ⟨K, _, _, κ, ha, hs, hκ⟩ := oneParticle_map hm
  have h1 := h.pp
  rw [ctInner_eq hκ, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖cvec κ F‖ ^ 2 = p := by
    apply Complex.ofReal_injective; rw [← h1]; simp
  rw [← h2]; positivity

section Vacuum
variable {m : ℝ}

section
variable (V : FreeFieldVacuum m H)

lemma norm_weyl (F : RealTestFunction) (ψ : H) : ‖V.weyl F ψ‖ = ‖ψ‖ := by
  have h := (Unitary.mem_iff.mp (V.weyl_mem_unitary F)).1
  exact ((V.weyl F).norm_map_iff_adjoint_comp_self.mpr h) ψ

end

omit [CompleteSpace H] in
/-- The phase in the Weyl relations of a mode. Only the Weyl relations are used. -/
lemma weylFn_mul {W : RealTestFunction → (H →L[ℂ] H)}
    (hW : ∀ F G, W F * W G = cexp (-(I * ((oneParticleInner m F G).im : ℂ))) • W (F + G))
    (hm : 0 < m) {F : CTest} {p q : ℝ} (h : GaugeMode m F p q) (ζ w : ℂ) :
    W (modeFn F (q - p) ζ) * W (modeFn F (q - p) w)
      = cexp (I * (((ζ * conj w).im : ℝ) : ℂ)) • W (modeFn F (q - p) (ζ + w)) := by
  rw [hW, modeFn_add, inner_modeFn_self hm h]
  congr 2
  have hC : q - p ≠ 0 := (sub_pos.mpr h.lt).ne'
  have : ((ζ * conj w * p + conj ζ * w * q) / ((q - p : ℝ) : ℂ)).im = -(ζ * conj w).im := by
    rw [Complex.div_ofReal_im, div_eq_iff hC]
    simp only [add_im, mul_im, mul_re, conj_re, conj_im, ofReal_re, ofReal_im]
    ring
  rw [this]; push_cast; ring

lemma modeOp_mul (V : FreeFieldVacuum m H) (hm : 0 < m) {F : CTest} {p q : ℝ}
    (h : GaugeMode m F p q) (ζ w : ℂ) :
    modeOp V F (q - p) ζ * modeOp V F (q - p) w
      = cexp (I * (((ζ * conj w).im : ℝ) : ℂ)) • modeOp V F (q - p) (ζ + w) :=
  weylFn_mul V.weyl_mul hm h ζ w

omit [CompleteSpace H] in
/-- Joint vacuum expectation of two modes. Only the Weyl relations and the vacuum functional are
used. -/
theorem jointGauss_of_weyl {W : RealTestFunction → (H →L[ℂ] H)} {Ω : H}
    (hW : ∀ F G, W F * W G = cexp (-(I * ((oneParticleInner m F G).im : ℂ))) • W (F + G))
    (hΩ : ∀ F, ⟪Ω, W F Ω⟫_ℂ = ((Real.exp (-((oneParticleInner m F F).re / 2)) : ℝ) : ℂ))
    (hm : 0 < m) {F F' : CTest} {p q p' q' : ℝ} (h : GaugeMode m F p q)
    (h' : GaugeMode m F' p' q') {T : ℂ} (hT : ctInner m F.bar F' = T)
    (hT' : ctInner m F'.bar F = T) (h0 : ctInner m F F' = 0) (h0' : ctInner m F.bar F'.bar = 0) :
    JointGauss Ω (fun ζ => W (modeFn F (q - p) ζ)) (fun ζ => W (modeFn F' (q' - p') ζ))
      (p / (q - p)) (p' / (q' - p')) (T / ((Real.sqrt ((q - p) * (q' - p')) : ℝ) : ℂ)) := by
  intro ζ w
  have hC := sub_pos.mpr h.lt
  have hC' := sub_pos.mpr h'.lt
  set M : ℂ := T / ((Real.sqrt ((q - p) * (q' - p')) : ℝ) : ℂ) with hM
  set G := modeFn F (q - p) ζ
  set G' := modeFn F' (q' - p') w
  have cross : oneParticleInner m G G' = ((-(2 * (ζ * w * conj M).re) : ℝ) : ℂ) := by
    obtain ⟨K, _, _, κ, ha, hs, hκ⟩ := oneParticle_map hm
    have h1 : ctInner m F F'.bar = conj T := by
      rw [ctInner_eq hκ, ← inner_conj_symm, ← ctInner_eq hκ, hT']
    rw [← hκ, kappa_modeFn ha hs, kappa_modeFn ha hs, inner_modeFn, ← ctInner_eq hκ,
      ← ctInner_eq hκ, ← ctInner_eq hκ, ← ctInner_eq hκ, h0, h0', hT, h1]
    have e2 : ((2 * (ζ * w * conj M).re : ℝ) : ℂ) = ζ * w * conj M + conj ζ * conj w * M := by
      have := Complex.add_conj (ζ * w * conj M)
      rw [← this]; simp
    rw [ofReal_neg, e2, hM, Real.sqrt_mul hC.le, ofReal_mul]
    simp only [map_div₀, map_mul, conj_ofReal]
    ring
  have self1 : (oneParticleInner m G G).re = 2 * ((p / (q - p) + 1 / 2) * ‖ζ‖ ^ 2) := by
    rw [inner_modeFn_self hm h, Complex.div_ofReal_re, ← Complex.normSq_eq_norm_sq, normSq_apply]
    simp only [add_re, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
    field_simp
    ring
  have self2 : (oneParticleInner m G' G').re = 2 * ((p' / (q' - p') + 1 / 2) * ‖w‖ ^ 2) := by
    rw [inner_modeFn_self hm h', Complex.div_ofReal_re, ← Complex.normSq_eq_norm_sq, normSq_apply]
    simp only [add_re, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
    field_simp
    ring
  have sum : (oneParticleInner m (G + G') (G + G')).re
      = (oneParticleInner m G G).re + (oneParticleInner m G' G').re
        + 2 * (oneParticleInner m G G').re := by
    obtain ⟨K, _, _, κ, ha, hs, hκ⟩ := oneParticle_map hm
    rw [← hκ, ← hκ, ← hκ, ← hκ, ha, inner_add_left, inner_add_right, inner_add_right]
    have : (⟪κ G', κ G⟫_ℂ).re = (⟪κ G, κ G'⟫_ℂ).re := by
      rw [← inner_conj_symm, conj_re]
    simp only [add_re, this]; ring
  have hmul : W G (W G' Ω) = (W G * W G') Ω := rfl
  rw [hmul, hW, smul_apply, inner_smul_right, hΩ, sum, self1,
    self2, cross]
  simp only [ofReal_im, ofReal_re, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul]
  rw [← ofReal_exp]
  congr 2
  ring

theorem jointGauss_of_gauge (V : FreeFieldVacuum m H) (hm : 0 < m) {F F' : CTest} {p q p' q' : ℝ}
    (h : GaugeMode m F p q)
    (h' : GaugeMode m F' p' q') {T : ℂ} (hT : ctInner m F.bar F' = T)
    (hT' : ctInner m F'.bar F = T) (h0 : ctInner m F F' = 0) (h0' : ctInner m F.bar F'.bar = 0) :
    JointGauss V.vacuum (modeOp V F (q - p)) (modeOp V F' (q' - p')) (p / (q - p)) (p' / (q' - p'))
      (T / ((Real.sqrt ((q - p) * (q' - p')) : ℝ) : ℂ)) :=
  jointGauss_of_weyl V.weyl_mul V.vacuum_weyl hm h h' hT hT' h0 h0'

variable (V : FreeFieldVacuum m H)

/-- The matrix elements of Weyl operators between vectors `weyl F Ω`. -/
lemma inner_weyl_weyl (hm : 0 < m) (F G : RealTestFunction) :
    ⟪V.weyl F V.vacuum, V.weyl G V.vacuum⟫_ℂ
      = cexp (I * ((oneParticleInner m F G).im : ℂ)
        - (((oneParticleInner m F F).re + (oneParticleInner m G G).re
          - 2 * (oneParticleInner m F G).re) / 2 : ℝ)) := by
  obtain ⟨K, _, _, κ, ha, hs, hκ⟩ := oneParticle_map hm
  set F' := rsmul (-1) F with hF'
  have hκF' : κ F' = -κ F := by rw [hF', hs]; simp
  -- `weyl F' = (weyl F)⋆`
  have h0 : V.weyl (F' + F) = 1 := by
    set Z := F' + F with hZ
    have hκZ : κ Z = 0 := by rw [hZ, ha, hκF']; simp
    have hZZ : Z + Z = Z := by
      refine Subtype.ext (funext fun x => ?_)
      simp only [hZ, hF', add_val, rsmul_val, Pi.add_apply]; ring
    have h1 : V.weyl Z * V.weyl Z = V.weyl Z := by
      rw [V.weyl_mul, ← hκ, hκZ, hZZ]; simp
    have hu := (Unitary.mem_iff.mp (V.weyl_mem_unitary Z)).1
    calc V.weyl Z = star (V.weyl Z) * V.weyl Z * V.weyl Z := by rw [hu, one_mul]
      _ = star (V.weyl Z) * (V.weyl Z * V.weyl Z) := mul_assoc _ _ _
      _ = 1 := by rw [h1, hu]
  have h1 : V.weyl F' * V.weyl F = 1 := by
    rw [V.weyl_mul, h0, ← hκ, hκF', inner_neg_left, inner_self_eq_norm_sq_to_K]
    have : ((-((‖κ F‖ : ℂ) ^ 2)) : ℂ).im = 0 := by rw [← ofReal_pow, ← ofReal_neg, ofReal_im]
    simp only [Complex.coe_algebraMap] at *
    rw [this]; simp
  have hstar : star (V.weyl F) = V.weyl F' := by
    have hu := (Unitary.mem_iff.mp (V.weyl_mem_unitary F)).2
    calc star (V.weyl F) = V.weyl F' * V.weyl F * star (V.weyl F) := by rw [h1, one_mul]
      _ = V.weyl F' := by rw [mul_assoc, hu, mul_one]
  have h2 : ⟪V.weyl F V.vacuum, V.weyl G V.vacuum⟫_ℂ
      = ⟪V.vacuum, (V.weyl F' * V.weyl G) V.vacuum⟫_ℂ := by
    rw [← hstar, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right]
  rw [h2, V.weyl_mul, smul_apply, inner_smul_right, V.vacuum_weyl, ofReal_exp,
    ← Complex.exp_add]
  congr 1
  rw [← hκ, ← hκ, ← hκ, ← hκ, ← hκ, ha, hκF']
  have e1 : (⟪κ G, κ F⟫_ℂ).re = (⟪κ F, κ G⟫_ℂ).re := by rw [← inner_conj_symm, conj_re]
  have e2 : (⟪-κ F + κ G, -κ F + κ G⟫_ℂ).re
      = (⟪κ F, κ F⟫_ℂ).re + (⟪κ G, κ G⟫_ℂ).re - 2 * (⟪κ F, κ G⟫_ℂ).re := by
    simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, add_re, neg_re, e1]
    ring
  rw [e2, inner_neg_left, neg_im]
  push_cast
  ring

/-- Weyl operators of a mode are strongly continuous. -/
lemma continuous_modeOp (hm : 0 < m) (F : CTest) (C : ℝ) (ψ : H) :
    Continuous fun ζ => modeOp V F C ζ ψ := by
  obtain ⟨K, _, _, κ, ha, hs, hκ⟩ := oneParticle_map hm
  have hκc : Continuous fun ζ => κ (modeFn F C ζ) := by
    simp only [kappa_modeFn ha hs]
    exact continuous_const.smul ((continuous_conj.smul continuous_const).sub
      (continuous_id.smul continuous_const))
  -- vectors `weyl G Ω`
  have base : ∀ G, Continuous fun ζ => modeOp V F C ζ (V.weyl G V.vacuum) := fun G => by
    have e : (fun ζ => modeOp V F C ζ (V.weyl G V.vacuum)) = fun ζ =>
        cexp (-(I * ((oneParticleInner m (modeFn F C ζ) G).im : ℂ)))
          • V.weyl (modeFn F C ζ + G) V.vacuum := by
      funext ζ
      have : modeOp V F C ζ (V.weyl G V.vacuum) = (V.weyl (modeFn F C ζ) * V.weyl G) V.vacuum := rfl
      rw [this, V.weyl_mul, smul_apply]
    rw [e]
    refine Continuous.smul ?_ ?_
    · simp only [← hκ]
      exact (((continuous_ofReal.comp (continuous_im.comp
        (hκc.inner continuous_const))).const_mul I).neg).cexp
    · rw [continuous_iff_continuousAt]
      intro ζ₀
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun ζ => ‖V.weyl (modeFn F C ζ + G) V.vacuum
          - V.weyl (modeFn F C ζ₀ + G) V.vacuum‖ ^ 2) (𝓝 ζ₀) (𝓝 0) := by
        have e2 : ∀ ζ, ‖V.weyl (modeFn F C ζ + G) V.vacuum
            - V.weyl (modeFn F C ζ₀ + G) V.vacuum‖ ^ 2
            = 2 - 2 * (⟪V.weyl (modeFn F C ζ + G) V.vacuum,
              V.weyl (modeFn F C ζ₀ + G) V.vacuum⟫_ℂ).re := fun ζ => by
          rw [@norm_sub_sq ℂ, norm_weyl, norm_weyl, V.vacuum_norm]
          simp only [RCLike.re_to_complex]; ring
        simp only [e2, inner_weyl_weyl V hm, ← hκ, ha]
        have hc : Continuous fun ζ => 2 - 2 * (cexp (I * ((⟪κ (modeFn F C ζ) + κ G,
            κ (modeFn F C ζ₀) + κ G⟫_ℂ).im : ℂ) - ((((⟪κ (modeFn F C ζ) + κ G,
            κ (modeFn F C ζ) + κ G⟫_ℂ).re + (⟪κ (modeFn F C ζ₀) + κ G,
            κ (modeFn F C ζ₀) + κ G⟫_ℂ).re - 2 * (⟪κ (modeFn F C ζ) + κ G,
            κ (modeFn F C ζ₀) + κ G⟫_ℂ).re) / 2 : ℝ) : ℂ))).re := by
          have hx := hκc.add (continuous_const (y := κ G))
          have h1 := hx.inner (𝕜 := ℂ) (continuous_const (y := κ (modeFn F C ζ₀) + κ G))
          have h2 := hx.inner (𝕜 := ℂ) hx
          refine continuous_const.sub
              (continuous_const.mul (continuous_re.comp (Continuous.cexp ?_)))
          refine ((continuous_ofReal.comp (continuous_im.comp h1)).const_mul I).sub
            (continuous_ofReal.comp ?_)
          exact (((continuous_re.comp h2).add continuous_const).sub
            ((continuous_re.comp h1).const_mul 2)).div_const 2
        have := hc.tendsto ζ₀
        convert this using 2
        have him : (⟪κ (modeFn F C ζ₀) + κ G, κ (modeFn F C ζ₀) + κ G⟫_ℂ).im = 0 :=
          inner_self_im (𝕜 := ℂ) _
        rw [him]
        simp only [ofReal_zero, mul_zero, zero_sub]
        have : ∀ r : ℝ, (r + r - 2 * r) / 2 = 0 := fun r => by ring
        rw [this]; simp
      have := (Real.continuous_sqrt.tendsto 0).comp hsq
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
  -- all vectors
  have hspan : ∀ φ ∈ Submodule.span ℂ (Set.range fun G => V.weyl G V.vacuum),
      Continuous fun ζ => modeOp V F C ζ φ := fun φ hφ => by
    induction hφ using Submodule.span_induction with
    | mem x hx => obtain ⟨G, rfl⟩ := hx; exact base G
    | zero => simpa using continuous_const
    | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
    | smul c x _ hx => simp only [map_smul]; exact hx.const_smul c
  have hψ : ψ ∈ closure (Submodule.span ℂ (Set.range fun G => V.weyl G V.vacuum) : Set H) := by
    rw [← Submodule.topologicalClosure_coe, V.cyclic]; trivial
  rw [Metric.continuous_iff]
  intro ζ₀ δ hδ
  obtain ⟨φ, hφ, hd⟩ := Metric.mem_closure_iff.mp hψ (δ / 3) (by positivity)
  obtain ⟨r, hr, hr'⟩ := Metric.continuous_iff.mp (hspan φ hφ) ζ₀ (δ / 3) (by positivity)
  refine ⟨r, hr, fun ζ hζ => ?_⟩
  have h1 : ∀ z, dist (modeOp V F C z ψ) (modeOp V F C z φ) < δ / 3 := fun z => by
    rw [dist_eq_norm, ← map_sub, modeOp, norm_weyl, ← dist_eq_norm]; exact hd
  have h2 := hr' ζ hζ
  have h3 := h1 ζ₀
  rw [dist_comm] at h3
  calc _ ≤ _ := dist_triangle4 _ (modeOp V F C ζ φ) (modeOp V F C ζ₀ φ) _
    _ < δ / 3 + δ / 3 + δ / 3 := add_lt_add (add_lt_add (h1 ζ) h2) h3
    _ = δ := by ring

theorem weylMode_of_gauge (hm : 0 < m) {F : CTest} {p q : ℝ} (h : GaugeMode m F p q) :
    WeylMode (modeOp V F (q - p)) :=
  ⟨fun _ => V.weyl_mem_unitary _, modeOp_mul V hm h, continuous_modeOp V hm F _⟩

end Vacuum

end N16
