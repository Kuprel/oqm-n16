import N16.Field.OneParticle

/-!
# Existence of the free field vacuum

The normalised coherent state kernel on the one-particle space is positive semidefinite, so it is
the Gram kernel of a total family of vectors `e f` in a Hilbert space. The Weyl operators are the
shifts `e g ↦ exp(-i Im⟪f, g⟫) e (f + g)`, and the vacuum is `e 0`.

Paper: Section 2.
-/

open scoped ComplexConjugate InnerProductSpace
open VacuumBellSeparation

namespace N16.Fock

section Kernel
open scoped Matrix ComplexOrder
open Matrix

/-- Gram matrices are positive semidefinite. -/
theorem posSemidef_gram' {n E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : n → E) :
    (Matrix.of fun i j => ⟪v i, v j⟫_ℂ).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp
  · have h : (x.sum fun i xi => x.sum fun j xj => star xi * (Matrix.of fun i j => ⟪v i, v j⟫_ℂ) i j
        * xj) = ⟪x.sum fun i a => a • v i, x.sum fun i a => a • v i⟫_ℂ := by
      simp only [Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, of_apply,
        RCLike.star_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h, inner_self_eq_norm_sq_to_K]
    norm_cast
    positivity

theorem posSemidef_powers {n : Type*} {A : Matrix n n ℂ} (hA : A.PosSemidef) (k : ℕ) :
    (Matrix.of fun i j => A i j ^ k).PosSemidef := by
  induction k with
  | zero =>
    have h := posSemidef_gram' (fun _ : n => (1 : ℂ))
    simpa using h
  | succ k ih =>
    have h := PosSemidef.hadamard (𝕜 := ℂ) ih hA
    have h2 : (Matrix.of fun i j => A i j ^ (k + 1)) = (Matrix.of fun i j => A i j ^ k) ⊙ A := by
      ext i j
      simp [pow_succ]
    rw [h2]
    exact h

/-- The entrywise exponential of a positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_exp {n : Type*} {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (Matrix.of fun i j => Complex.exp (A i j)).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have h := hA.isHermitian.apply i j
    simp only [conjTranspose_apply, of_apply, RCLike.star_def] at h ⊢
    rw [← Complex.exp_conj, h]
  · have h1 : HasSum (fun k : ℕ => ((k.factorial : ℂ))⁻¹ *
        x.sum fun i xi => x.sum fun j xj => star xi * A i j ^ k * xj)
        (x.sum fun i xi => x.sum fun j xj => star xi * Complex.exp (A i j) * xj) := by
      simp only [Finsupp.sum, Finset.mul_sum]
      refine hasSum_sum fun i _ => hasSum_sum fun j _ => ?_
      have h0 := NormedSpace.expSeries_div_hasSum_exp (A i j)
      rw [← Complex.exp_eq_exp_ℂ] at h0
      have h2 : (fun k : ℕ => ((k.factorial : ℂ))⁻¹ * (star (x i) * A i j ^ k * x j)) =
          fun k : ℕ => star (x i) * (A i j ^ k / (k.factorial : ℂ)) * x j := by
        funext k
        rw [div_eq_inv_mul]
        ring
      rw [h2]
      exact (h0.mul_left (star (x i))).mul_right (x j)
    refine h1.nonneg fun k => mul_nonneg ?_ ((posSemidef_powers hA k).2 x)
    positivity

/-- The normalised coherent state kernel `exp(⟪f, g⟫ - ‖f‖²/2 - ‖g‖²/2)`. -/
noncomputable def cohKer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f g : E) : ℂ :=
  Complex.exp (⟪f, g⟫_ℂ - ((‖f‖ ^ 2 / 2 + ‖g‖ ^ 2 / 2 : ℝ) : ℂ))

theorem posSemidef_cohKer {n E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : n → E) : (Matrix.of fun i j => cohKer (v i) (v j)).PosSemidef := by
  have h1 := posSemidef_exp (posSemidef_gram' v)
  have h2 := posSemidef_gram' (fun i : n => ((Real.exp (-(‖v i‖ ^ 2 / 2)) : ℝ) : ℂ))
  have h := PosSemidef.hadamard (𝕜 := ℂ) h1 h2
  have h3 : (Matrix.of fun i j => cohKer (v i) (v j)) =
      (Matrix.of fun i j => Complex.exp ((Matrix.of fun i j => ⟪v i, v j⟫_ℂ) i j)) ⊙
      (Matrix.of fun i j => ⟪((Real.exp (-(‖v i‖ ^ 2 / 2)) : ℝ) : ℂ),
        ((Real.exp (-(‖v j‖ ^ 2 / 2)) : ℝ) : ℂ)⟫_ℂ) := by
    ext i j
    simp only [of_apply, hadamard_apply, cohKer, RCLike.inner_apply, Complex.conj_ofReal]
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h3]
  exact h

/-- Coherent vectors: a Hilbert space with a total family having the coherent state kernel. -/
theorem exists_coherent {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {X : Type}
    (v : X → E) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (e : X → H), (∀ x y, ⟪e x, e y⟫_ℂ = cohKer (v x) (v y)) ∧
      (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤ := by
  let K : Matrix X X (ℂ →L[ℂ] ℂ) :=
    Matrix.of fun x y => cohKer (v x) (v y) • ContinuousLinearMap.id ℂ ℂ
  have hherm : ∀ x y, conj (cohKer (v y) (v x)) = cohKer (v x) (v y) := fun x y => by
    have h1 := (posSemidef_cohKer v).isHermitian.apply x y
    exact h1
  have hK : K.PosSemidef := by
    have h := posSemidef_cohKer v
    have h' := (RKHS.posSemidef_tfae (K := K)).out 0 2
    refine h'.2 ⟨?_, fun w => ?_⟩
    · ext x y
      have hid : star (ContinuousLinearMap.id ℂ ℂ) = ContinuousLinearMap.id ℂ ℂ :=
        star_one (ℂ →L[ℂ] ℂ)
      simp [K, Matrix.conjTranspose_apply, ← hherm x y, star_smul, hid]
    · have h2 := (Complex.le_def.1 (h.2 w)).1
      have h3 : (w.sum fun x a => w.sum fun x' a' => ⟪K x' x a, a'⟫_ℂ)
          = star (w.sum fun i xi => w.sum fun j xj =>
            star xi * (Matrix.of fun i j => cohKer (v i) (v j)) i j * xj) := by
        simp only [Finsupp.sum, star_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp [K, mul_comm, mul_left_comm]
      rw [h3]
      change 0 ≤ Complex.re (conj _)
      rw [Complex.conj_re]
      exact h2
  have : Fact K.PosSemidef := ⟨hK⟩
  refine ⟨RKHS.OfKernel K, inferInstance, inferInstance, inferInstance,
    fun x => RKHS.kerFun (RKHS.OfKernel K) x 1, fun x y => ?_, ?_⟩
  · rw [← RKHS.kernel_inner, RKHS.OfKernel.kernel_ofKernel]
    simp [K, hherm x y]
  · rw [← RKHS.kerFun_dense (H := RKHS.OfKernel K)]
    congr 1
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨x, rfl⟩
      exact ⟨x, 1, rfl⟩
    · rintro _ ⟨x, a, rfl⟩
      have : RKHS.kerFun (RKHS.OfKernel K) x a = a • RKHS.kerFun (RKHS.OfKernel K) x 1 := by
        rw [← map_smul]; simp
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

end Kernel

section Extension
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A map between total families which preserves inner products extends to a bounded operator
preserving inner products. -/
theorem exists_extension {X : Type*} {e e' : X → H}
    (he : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (h : ∀ x y, ⟪e' x, e' y⟫_ℂ = ⟪e x, e y⟫_ℂ) :
    ∃ T : H →L[ℂ] H, (∀ x, T (e x) = e' x) ∧ star T * T = 1 := by
  let L := Finsupp.linearCombination ℂ e
  let L' := Finsupp.linearCombination ℂ e'
  have hd : DenseRange L := by
    rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]
    exact Submodule.dense_iff_topologicalClosure_eq_top.2 he
  have hin : ∀ a b, ⟪L' a, L' b⟫_ℂ = ⟪L a, L b⟫_ℂ := by
    intro a b
    simp only [L, L', Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, h]
  have hn : ∀ a, ‖L' a‖ = ‖L a‖ := by
    intro a
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hin]
  have hT : ∀ a, L'.extendOfNorm L (L a) = L' a :=
    fun a => LinearMap.extendOfNorm_eq hd ⟨1, fun x => by rw [hn, one_mul]⟩ a
  refine ⟨L'.extendOfNorm L, fun x => ?_, ?_⟩
  · have := hT (Finsupp.single x 1)
    simpa [L, L'] using this
  · have hc : ∀ u : H, star (L'.extendOfNorm L) (L'.extendOfNorm L u) = u := by
      intro u
      refine hd.induction_on (p := fun u => star (L'.extendOfNorm L) (L'.extendOfNorm L u) = u) u
        (isClosed_eq (by fun_prop) continuous_id) fun a => ?_
      refine hd.eq_of_inner_left ℂ fun b => ?_
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, hT, hT, hin]
    ext u
    exact hc u

omit [CompleteSpace H] in
/-- Bounded operators which agree on a total family are equal. -/
theorem ext_total {X : Type*} {e : X → H}
    (he : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤) {S T : H →L[ℂ] H}
    (h : ∀ x, S (e x) = T (e x)) : S = T :=
  ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 he)
    (by rintro _ ⟨x, rfl⟩; exact h x)

end Extension

section Weyl
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Weyl phase `exp(-i Im⟪f, g⟫)`. -/
noncomputable def phase (f g : E) : ℂ := Complex.exp (-(Complex.I * ((⟪f, g⟫_ℂ).im : ℂ)))

theorem phase_cocycle (f g k : E) :
    phase g k * phase f (g + k) = phase f g * phase (f + g) k := by
  simp only [phase, ← Complex.exp_add, inner_add_left, inner_add_right, Complex.add_im]
  congr 1
  push_cast
  ring

/-- The shift by `f`, with the Weyl phase, preserves the coherent state kernel. -/
theorem cohKer_shift (f g k : E) :
    conj (phase f g) * (phase f k * cohKer (f + g) (f + k)) = cohKer g k := by
  simp only [phase, cohKer, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  have h1 := norm_add_sq (𝕜 := ℂ) f g
  have h2 := norm_add_sq (𝕜 := ℂ) f k
  simp only [RCLike.re_eq_complex_re] at h1 h2
  rw [h1, h2]
  have h3 : ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h4 : ⟪g, f⟫_ℂ = conj ⟪f, g⟫_ℂ := (inner_conj_symm g f).symm
  simp only [inner_add_left, inner_add_right, h3, h4]
  generalize ⟪f, g⟫_ℂ = z
  generalize ⟪f, k⟫_ℂ = w
  generalize ⟪g, k⟫_ℂ = u
  apply Complex.ext
  · simp [-Complex.ofReal_pow]; ring
  · simp [-Complex.ofReal_pow]; ring

/-- Weyl operators from a total family of coherent vectors. -/
theorem weyl_of_coherent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : AddSubgroup E) (e : A → H)
    (hk : ∀ x y : A, ⟪e x, e y⟫_ℂ = cohKer (x : E) (y : E))
    (he : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤) :
    ∃ W : A → (H →L[ℂ] H), (∀ f, W f ∈ unitary (H →L[ℂ] H)) ∧
      (∀ f g : A, W f * W g = phase (f : E) (g : E) • W (f + g)) ∧ ∀ f, W f (e 0) = e f := by
  have hW : ∀ f : A, ∃ T : H →L[ℂ] H, (∀ g, T (e g) = phase (f : E) (g : E) • e (f + g)) ∧
      star T * T = 1 := fun f => by
    refine exists_extension he fun g k => ?_
    rw [inner_smul_left, inner_smul_right, hk, hk]
    exact cohKer_shift (f : E) (g : E) (k : E)
  choose W hW1 hW2 using hW
  have hmul : ∀ f g : A, W f * W g = phase (f : E) (g : E) • W (f + g) := fun f g => by
    refine ext_total he fun k => ?_
    simp only [mul_apply_eq_comp, smul_apply, hW1, map_smul,
      smul_smul, add_assoc]
    congr 1
    exact phase_cocycle (f : E) (g : E) (k : E)
  have h0 : W 0 = 1 := ext_total he fun k => by simp [hW1, phase]
  have hright : ∀ f : A, W f * W (-f) = 1 := fun f => by
    rw [hmul, add_neg_cancel, h0]
    have : (⟪(f : E), (f : E)⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) (f : E)
    have h2 : phase (f : E) ((-f : A) : E) = 1 := by
      rw [phase, NegMemClass.coe_neg, inner_neg_right, Complex.neg_im, this]; simp
    rw [h2, one_smul]
  refine ⟨W, fun f => ?_, hmul, fun f => by simp [hW1, phase]⟩
  refine Unitary.mem_iff.2 ⟨hW2 f, ?_⟩
  rw [left_inv_eq_right_inv (hW2 f) (hright f), hright f]

end Weyl

/-- The zero test function. -/
def zeroTest : RealTestFunction := ⟨0, contDiff_const, HasCompactSupport.zero⟩

/-- The image of the one-particle map, as an additive group. -/
def imageGroup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (κ : RealTestFunction → E) (hadd : ∀ F G, κ (F + G) = κ F + κ G)
    (hsmul : ∀ (c : ℝ) F, κ (rsmul c F) = (c : ℂ) • κ F) : AddSubgroup E where
  carrier := Set.range κ
  add_mem' := by
    rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩
    exact ⟨F + G, hadd F G⟩
  zero_mem' := ⟨rsmul 0 zeroTest, by rw [hsmul]; simp⟩
  neg_mem' := by
    rintro _ ⟨F, rfl⟩
    exact ⟨rsmul (-1) F, by rw [hsmul]; simp⟩

end N16.Fock

namespace N16
open Fock

/-- For every mass `m > 0` a vacuum Weyl system of the free field exists. -/
theorem freeFieldVacuum_exists (m : ℝ) (hm : 0 < m) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H), Nonempty (FreeFieldVacuum m H) := by
  obtain ⟨E, _, _, κ, hadd, hsmul, hin⟩ := oneParticle_map hm
  let A := imageGroup κ hadd hsmul
  let k : RealTestFunction → A := fun F => ⟨κ F, F, rfl⟩
  obtain ⟨H, _, _, _, e, hk, he⟩ := exists_coherent (fun x : A => (x : E))
  obtain ⟨W, hW1, hW2, hW3⟩ := weyl_of_coherent A e hk he
  refine ⟨H, inferInstance, inferInstance, inferInstance, ⟨{
    weyl := fun F => W (k F)
    vacuum := e 0
    weyl_mem_unitary := fun F => hW1 _
    weyl_mul := fun F G => ?_
    vacuum_norm := ?_
    vacuum_weyl := fun F => ?_
    cyclic := ?_ }⟩⟩
  · have h : k F + k G = k (F + G) := Subtype.ext (hadd F G).symm
    rw [hW2, h, ← hin]
    rfl
  · have h : ⟪e 0, e 0⟫_ℂ = 1 := by rw [hk]; simp [cohKer]
    rw [@norm_eq_sqrt_re_inner ℂ, h]
    simp
  · have h : (⟪κ F, κ F⟫_ℂ).re = ‖κ F‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (κ F)
    rw [hW3, hk, ← hin, h, Complex.ofReal_exp]
    simp only [cohKer, k, ZeroMemClass.coe_zero, inner_zero_left, norm_zero]
    congr 1
    norm_cast
    simp
  · have h : (Set.range fun F => W (k F) (e 0)) = Set.range e := by
      ext u
      constructor
      · rintro ⟨F, rfl⟩
        exact ⟨k F, (hW3 _).symm⟩
      · rintro ⟨⟨_, F, rfl⟩, rfl⟩
        exact ⟨F, hW3 _⟩
    rw [h, he]

end N16
