import N16.Violation.Packet
import N16.Field.OneParticle

/-!
# Packets as test functions

The complex test function `Packet.val` of a packet is smooth and compactly supported in the wedge,
which gives `Packet.toCT` and its support. In boost coordinates its one-particle wave function is
`Packet.amp`, and the substitution `p¹ = -μ sinh θ` turns the one-particle inner product into
`ampInner`.

Paper: Section 4.
-/

open scoped ComplexConjugate ContDiff Topology InnerProductSpace
open VacuumBellSeparation Complex MeasureTheory

namespace N16

namespace Geo

/-- The packet coordinates `(s, y, z) ↦ x`. -/
noncomputable def coord (σ e : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : Spacetime :=
  (-σ * q.2.1 * Real.sinh q.1, !₂[e + σ * q.2.1 * Real.cosh q.1, q.2.2.1, q.2.2.2])

lemma continuous_coord (σ e : ℝ) : Continuous (coord σ e) := by
  unfold coord
  refine Continuous.prodMk (by fun_prop) ?_
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- Inversion of the boost coordinates in the wedge. -/
lemma boost_inv {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {t v : ℝ} (h : |t| < v) :
    0 < Real.sqrt (v ^ 2 - t ^ 2) ∧
    -σ * Real.sqrt (v ^ 2 - t ^ 2) * Real.sinh (σ * (Real.log ((v - t) / (v + t)) / 2)) = t ∧
    Real.sqrt (v ^ 2 - t ^ 2) * Real.cosh (σ * (Real.log ((v - t) / (v + t)) / 2)) = v := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have ha : 0 < v - t := by linarith
  have hb : 0 < v + t := by linarith
  have hy : Real.sqrt (v ^ 2 - t ^ 2) = Real.exp ((Real.log (v - t) + Real.log (v + t)) / 2) := by
    rw [show v ^ 2 - t ^ 2 = (v - t) * (v + t) by ring,
      Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity),
      ← Real.exp_add, add_halves, Real.exp_add, Real.exp_log ha, Real.exp_log hb]
  have hE1 : Real.sqrt (v ^ 2 - t ^ 2) * Real.exp (Real.log ((v - t) / (v + t)) / 2) = v - t := by
    rw [hy, Real.log_div ha.ne' hb.ne', ← Real.exp_add]
    conv_rhs => rw [← Real.exp_log ha]
    congr 1; ring
  have hE2 : Real.sqrt (v ^ 2 - t ^ 2) * Real.exp (-(Real.log ((v - t) / (v + t)) / 2)) = v + t :=
      by
    rw [hy, Real.log_div ha.ne' hb.ne', ← Real.exp_add]
    conv_rhs => rw [← Real.exp_log hb]
    congr 1; ring
  refine ⟨by rw [hy]; positivity, ?_, ?_⟩
  · rcases hσ with rfl | rfl
    · rw [one_mul, Real.sinh_eq]; linear_combination (-1 / 2) * hE1 + (1 / 2) * hE2
    · rw [neg_one_mul, Real.sinh_neg, Real.sinh_eq]
      linear_combination (-1 / 2) * hE1 + (1 / 2) * hE2
  · rcases hσ with rfl | rfl
    · rw [one_mul, Real.cosh_eq]; linear_combination (1 / 2) * hE1 + (1 / 2) * hE2
    · rw [neg_one_mul, Real.cosh_neg, Real.cosh_eq]
      linear_combination (1 / 2) * hE1 + (1 / 2) * hE2

lemma sigma_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

lemma contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ fun x : Spacetime => x.2 i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd

/-- Splitting off the first coordinate of `ℝ³`. -/
def e3 : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

lemma e3_apply (x : EuclideanSpace ℝ (Fin 3)) : e3 x = (x 0, (x 1, x 2)) := rfl

lemma volume_preserving_e3 : MeasurePreserving e3 := by
  unfold e3
  refine MeasurePreserving.trans (MeasurePreserving.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)) ?_
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)

/-- Splitting spacetime into the `(x⁰, x¹)` plane and the transverse plane. -/
def e4 : Spacetime ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  ((MeasurableEquiv.refl ℝ).prodCongr e3).trans MeasurableEquiv.prodAssoc.symm

lemma volume_preserving_e4 : MeasurePreserving e4 := by
  unfold e4
  refine MeasurePreserving.trans ((MeasurePreserving.id (volume : Measure ℝ)).prod
    volume_preserving_e3) ?_
  exact (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ × ℝ)).symm

/-- Fubini for a product of functions of `(x⁰, x¹)` and of `(x², x³)`. -/
lemma integral_split (g h : ℝ × ℝ → ℂ) :
    ∫ x : Spacetime, g (x.1, x.2 0) * h (x.2 1, x.2 2) = (∫ q, g q) * ∫ z, h z := by
  rw [← integral_prod_mul]
  exact volume_preserving_e4.integral_comp' (fun q : (ℝ × ℝ) × (ℝ × ℝ) => g q.1 * h q.2)

/-- Boost coordinates `(y, s) ↦ (x⁰, x¹)`. -/
noncomputable def plane (σ e : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (-σ * q.1 * Real.sinh q.2, e + σ * q.1 * Real.cosh q.2)

/-- The derivative of `plane`. -/
noncomputable def plane' (σ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-σ * Real.sinh q.2, -σ * q.1 * Real.cosh q.2;
       σ * Real.cosh q.2, σ * q.1 * Real.sinh q.2]).toContinuousLinearMap

lemma hasFDerivAt_plane (σ e : ℝ) (q : ℝ × ℝ) : HasFDerivAt (plane σ e) (plane' σ q) q := by
  unfold plane'
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => -σ * q.1) (-σ • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst.const_mul (-σ)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => σ * q.1) (σ • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst.const_mul σ
  have hs : HasFDerivAt (fun q : ℝ × ℝ => Real.sinh q.2)
      (Real.cosh q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (Real.hasDerivAt_sinh q.2).comp_hasFDerivAt q hasFDerivAt_snd
  have hc : HasFDerivAt (fun q : ℝ × ℝ => Real.cosh q.2)
      (Real.sinh q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (Real.hasDerivAt_cosh q.2).comp_hasFDerivAt q hasFDerivAt_snd
  refine HasFDerivAt.congr_fderiv ((h1.mul hs).prodMk ((h2.mul hc).const_add e)) ?_
  ext <;> simp [mul_comm]

lemma det_plane' {σ : ℝ} (hσ : σ * σ = 1) (q : ℝ × ℝ) : (plane' σ q).det = q.1 := by
  unfold plane'
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  linear_combination (q.1) * hσ + (σ * σ * q.1) * Real.cosh_sq_sub_sinh_sq q.2

lemma injOn_plane {σ : ℝ} (hσ : σ * σ = 1) (e : ℝ) :
    Set.InjOn (plane σ e) (Set.Ioi 0 ×ˢ Set.univ) := by
  rintro ⟨y, s⟩ ⟨hy, -⟩ ⟨y', s'⟩ ⟨hy', -⟩ h
  simp only [plane, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hy : 0 < y := hy
  have hy' : 0 < y' := hy'
  have h1' : y * Real.sinh s = y' * Real.sinh s' := by
    linear_combination (-σ) * h1 - (y * Real.sinh s - y' * Real.sinh s') * hσ
  have h2' : y * Real.cosh s = y' * Real.cosh s' := by
    linear_combination (σ) * h2 - (y * Real.cosh s - y' * Real.cosh s') * hσ
  have e1 : y * Real.exp s = y' * Real.exp s' := by
    rw [← Real.cosh_add_sinh, ← Real.cosh_add_sinh]; linear_combination h1' + h2'
  have e2 : y * Real.exp (-s) = y' * Real.exp (-s') := by
    rw [← Real.cosh_sub_sinh, ← Real.cosh_sub_sinh]; linear_combination h2' - h1'
  have hyy : y = y' := by
    have h3 : y * y = y' * y' := by
      have a1 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
      have a2 : Real.exp s' * Real.exp (-s') = 1 := by rw [← Real.exp_add]; simp
      linear_combination (y * Real.exp (-s)) * e1 + (y' * Real.exp s') * e2 - y * y * a1
        + y' * y' * a2
    nlinarith
  subst hyy
  have := Real.exp_injective (mul_left_cancel₀ hy.ne' e1)
  rw [this]

/-- The open wedge in the `(x⁰, x¹)` plane. -/
def pwedge (σ e : ℝ) : Set (ℝ × ℝ) := {q | |q.1| < σ * (q.2 - e)}

lemma plane_mem {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (e : ℝ) {q : ℝ × ℝ} (hq : 0 < q.1) :
    plane σ e q ∈ pwedge σ e ∧ σ * ((plane σ e q).2 - e) = q.1 * Real.cosh q.2 ∧
    σ * (plane σ e q).1 = -(q.1 * Real.sinh q.2) := by
  have h1 : σ * ((plane σ e q).2 - e) = q.1 * Real.cosh q.2 := by
    simp only [plane]; linear_combination (q.1 * Real.cosh q.2) * sigma_sq hσ
  have h3 : σ * (plane σ e q).1 = -(q.1 * Real.sinh q.2) := by
    simp only [plane]; linear_combination (-(q.1 * Real.sinh q.2)) * sigma_sq hσ
  refine ⟨?_, h1, h3⟩
  have h2 : |(plane σ e q).1| = q.1 * Real.sinh |q.2| := by
    have : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    simp only [plane, abs_mul, abs_neg, this, abs_of_pos hq, Real.abs_sinh, one_mul]
  change |(plane σ e q).1| < σ * ((plane σ e q).2 - e)
  rw [h1, h2, ← Real.cosh_abs q.2]
  exact mul_lt_mul_of_pos_left (Real.sinh_lt_cosh _) hq

lemma image_plane {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (e : ℝ) :
    plane σ e '' (Set.Ioi 0 ×ˢ Set.univ) = pwedge σ e := by
  ext x
  constructor
  · rintro ⟨q, ⟨hq, -⟩, rfl⟩
    exact (plane_mem hσ e hq).1
  · intro hx
    obtain ⟨h1, h2, h3⟩ := boost_inv hσ hx
    refine ⟨(_, _), ⟨h1, Set.mem_univ _⟩, Prod.ext h2 ?_⟩
    simp only [plane]
    rw [mul_assoc, h3]
    linear_combination (x.2 - e) * sigma_sq hσ

/-- Change to boost coordinates in the wedge. -/
lemma integral_pwedge {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (g : ℝ × ℝ → ℂ) :
    ∫ x in pwedge σ e, g x = ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.univ, (q.1 : ℂ) * g (plane σ e q) := by
  rw [← image_plane hσ e, integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_Ioi.prod MeasurableSet.univ)
    (fun q _ => (hasFDerivAt_plane σ e q).hasFDerivWithinAt) (injOn_plane (sigma_sq hσ) e)]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun q hq => ?_
  have hq : 0 < q.1 := hq.1
  simp only [det_plane' (sigma_sq hσ), abs_of_pos hq, Complex.real_smul]

/-- Spherical coordinates of the boosted packet, inverted at `plane`. -/
lemma boost_coords {σ y s t v : ℝ} (hσ : σ = 1 ∨ σ = -1) (hy : 0 < y) (hv : v = y * Real.cosh s)
    (ht : σ * t = -(y * Real.sinh s)) :
    Real.sqrt (v ^ 2 - t ^ 2) = y ∧ σ * (Real.log ((v - t) / (v + t)) / 2) = s := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ht' : t = -(σ * (y * Real.sinh s)) := by linear_combination σ * ht - t * hσ2
  constructor
  · rw [show v ^ 2 - t ^ 2 = y ^ 2 by
      rw [hv, ht']
      linear_combination y ^ 2 * Real.cosh_sq_sub_sinh_sq s - (y * Real.sinh s) ^ 2 * hσ2]
    exact Real.sqrt_sq hy.le
  · have h1 : v - t = y * Real.exp (σ * s) := by
      rw [hv, ht']
      rcases hσ with rfl | rfl
      · rw [one_mul, one_mul, ← Real.cosh_add_sinh]; ring
      · rw [neg_one_mul, neg_one_mul, ← Real.cosh_sub_sinh]; ring
    have h2 : v + t = y * Real.exp (-(σ * s)) := by
      rw [hv, ht']
      rcases hσ with rfl | rfl
      · rw [one_mul, one_mul, ← Real.cosh_sub_sinh]; ring
      · simp only [neg_one_mul, neg_neg, ← Real.cosh_add_sinh]; ring
    rw [h1, h2, mul_div_mul_left _ _ hy.ne', ← Real.exp_sub, Real.log_exp]
    linear_combination s * hσ2

lemma inner3 (p x : EuclideanSpace ℝ (Fin 3)) :
    ⟪p, x⟫_ℝ = p 0 * x 0 + (p 1 * x 1 + p 2 * x 2) := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring_nf

lemma mu_pos {m : ℝ} (hm : 0 < m) (k : ℝ × ℝ) : 0 < mu m k := by
  unfold mu; positivity

lemma dispersion_eq {m : ℝ} (hm : 0 < m) (p : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (h : p 0 = -(mu m (p 1, p 2) * Real.sinh θ)) :
    dispersion m p = mu m (p 1, p 2) * Real.cosh θ := by
  have hμ := mu_pos hm (p 1, p 2)
  have h2 : mu m (p 1, p 2) ^ 2 = m ^ 2 + (p 1 ^ 2 + p 2 ^ 2) := by
    unfold mu; exact Real.sq_sqrt (by positivity)
  unfold dispersion
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, h]
  linear_combination -h2 - mu m (p 1, p 2) ^ 2 * Real.cosh_sq_sub_sinh_sq θ

lemma measurableSet_pwedge (σ e : ℝ) : MeasurableSet (pwedge σ e) :=
  (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

lemma integrable_wave_mul (m : ℝ) (F : RealTestFunction) (p : EuclideanSpace ℝ (Fin 3)) :
    Integrable fun x : Spacetime =>
      cexp (I * ((dispersion m p * x.1 - ⟪p, x.2⟫_ℝ : ℝ) : ℂ)) * (F.1 x : ℂ) := by
  have hF := F.2.1.continuous
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  exact (F.2.2.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero).mul_left

/-- Sesquilinear expansion of the inner product. -/
lemma ctInner_eq {m : ℝ} (hm : 0 < m) (F F' : CTest) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) =>
      conj (oneParticle m F.1 p + I * oneParticle m F.2 p) *
        (oneParticle m F'.1 p + I * oneParticle m F'.2 p) *
        ((1 / (2 * (2 * Real.pi) ^ 3 * dispersion m p) : ℝ) : ℂ)) ∧
    ctInner m F F' = ∫ p : EuclideanSpace ℝ (Fin 3),
      conj (oneParticle m F.1 p + I * oneParticle m F.2 p) *
        (oneParticle m F'.1 p + I * oneParticle m F'.2 p) *
        ((1 / (2 * (2 * Real.pi) ^ 3 * dispersion m p) : ℝ) : ℂ) := by
  have h11 := integrable_oneParticle_mul hm F.1 F'.1
  have h22 := integrable_oneParticle_mul hm F.2 F'.2
  have h12 := integrable_oneParticle_mul hm F.1 F'.2
  have h21 := integrable_oneParticle_mul hm F.2 F'.1
  have key : (fun p : EuclideanSpace ℝ (Fin 3) =>
      conj (oneParticle m F.1 p + I * oneParticle m F.2 p) *
        (oneParticle m F'.1 p + I * oneParticle m F'.2 p) *
        ((1 / (2 * (2 * Real.pi) ^ 3 * dispersion m p) : ℝ) : ℂ)) = fun p =>
      (conj (oneParticle m F.1 p) * oneParticle m F'.1 p *
        ((1 / (2 * (2 * Real.pi) ^ 3 * dispersion m p) : ℝ) : ℂ) +
      conj (oneParticle m F.2 p) * oneParticle m F'.2 p *
        ((1 / (2 * (2 * Real.pi) ^ 3 * dispersion m p) : ℝ) : ℂ)) +
      I * (conj (oneParticle m F.1 p) * oneParticle m F'.2 p *
        ((1 / (2 * (2 * Real.pi) ^ 3 * dispersion m p) : ℝ) : ℂ) -
      conj (oneParticle m F.2 p) * oneParticle m F'.1 p *
        ((1 / (2 * (2 * Real.pi) ^ 3 * dispersion m p) : ℝ) : ℂ)) := by
    funext p
    simp only [map_add, map_mul, conj_I]
    linear_combination (-(conj (oneParticle m F.2 p) * oneParticle m F'.2 p *
        ((1 / (2 * (2 * Real.pi) ^ 3 * dispersion m p) : ℝ) : ℂ))) * I_mul_I
  rw [key]
  exact ⟨(h11.add h22).add ((h12.sub h21).const_mul I),
    ((integral_add (h11.add h22) ((h12.sub h21).const_mul I)).trans
      (congrArg₂ (· + ·) (integral_add h11 h22)
        ((integral_const_mul _ _).trans (congrArg (I * ·) (integral_sub h12 h21))))).symm⟩

/-- The substitution `t = -μ sinh θ` on the line. -/
lemma integral_sinh {μ : ℝ} (hμ : 0 < μ) (f : ℝ → ℂ) :
    ∫ t, f t = ∫ θ, ((μ * Real.cosh θ : ℝ) : ℂ) * f (-(μ * Real.sinh θ)) := by
  have h1 : ∀ θ ∈ (Set.univ : Set ℝ), HasDerivWithinAt (fun θ => -(μ * Real.sinh θ))
      (-(μ * Real.cosh θ)) Set.univ θ :=
    fun θ _ => ((Real.hasDerivAt_sinh θ).const_mul μ).neg.hasDerivWithinAt
  have h2 : Set.InjOn (fun θ => -(μ * Real.sinh θ)) Set.univ := fun a _ b _ hab =>
    Real.sinh_injective (mul_left_cancel₀ hμ.ne' (neg_injective hab))
  have h3 : (fun θ => -(μ * Real.sinh θ)) '' Set.univ = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ⟨Real.arsinh (-t / μ), Set.mem_univ _, ?_⟩
    simp only [Real.sinh_arsinh]
    field_simp
  have := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ h1 h2 f
  rw [h3, setIntegral_univ, setIntegral_univ] at this
  rw [this]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only
  rw [abs_neg, abs_of_pos (mul_pos hμ (Real.cosh_pos θ)), Complex.real_smul]

end Geo

open Geo

/-- The compact set carrying a packet. -/
def Packet.core (P : Packet) : Set Spacetime :=
  coord P.σ P.e '' (tsupport P.G ×ˢ tsupport P.η ×ˢ tsupport P.ζ)

lemma Packet.isCompact_core (P : Packet) : IsCompact P.core :=
  (P.hG'.prod (P.hη'.prod P.hζ')).image (continuous_coord _ _)

lemma Packet.core_wedge (P : Packet) {x : Spacetime} (hx : x ∈ P.core) :
    |x.1| < P.σ * (x.2 0 - P.e) := by
  obtain ⟨⟨s, y, z⟩, ⟨-, hy, -⟩, rfl⟩ := hx
  have hy : 0 < y := P.hη0 hy
  have h1 : P.σ * ((coord P.σ P.e (s, y, z)).2 0 - P.e) = y * Real.cosh s := by
    simp only [coord, PiLp.toLp_apply, Matrix.cons_val_zero]
    linear_combination (y * Real.cosh s) * sigma_sq P.hσ
  have h2 : |(coord P.σ P.e (s, y, z)).1| = y * Real.sinh |s| := by
    have : |P.σ| = 1 := by rcases P.hσ with h | h <;> simp [h]
    simp only [coord, abs_mul, abs_neg, this, abs_of_pos hy, Real.abs_sinh, one_mul]
  rw [h1, h2, ← Real.cosh_abs s]
  exact mul_lt_mul_of_pos_left (Real.sinh_lt_cosh _) hy

lemma Packet.core_of_val_ne (P : Packet) {x : Spacetime} (hx : P.val x ≠ 0) : x ∈ P.core := by
  unfold Packet.val at hx
  simp only at hx
  split_ifs at hx with h
  · obtain ⟨-, h2, h3⟩ := boost_inv P.hσ h
    refine ⟨(P.σ * (Real.log ((P.σ * (x.2 0 - P.e) - x.1) / (P.σ * (x.2 0 - P.e) + x.1)) / 2),
      Real.sqrt ((P.σ * (x.2 0 - P.e)) ^ 2 - x.1 ^ 2), (x.2 1, x.2 2)), ⟨?_, ?_, ?_⟩, ?_⟩
    · refine subset_tsupport _ fun h0 => hx ?_
      simp only at h0
      rw [h0]; simp
    · refine subset_tsupport _ fun h0 => hx ?_
      simp only at h0
      rw [h0]; simp
    · refine subset_tsupport _ fun h0 => hx ?_
      simp only at h0
      rw [h0]; simp
    · unfold coord
      refine Prod.ext h2 ?_
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [mul_assoc, h3]
        linear_combination (x.2 0 - P.e) * sigma_sq P.hσ
      · simp
      · simp
  · exact absurd rfl hx

lemma Packet.contDiffAt_val (P : Packet) {x : Spacetime} (hx : |x.1| < P.σ * (x.2 0 - P.e)) :
    ContDiffAt ℝ ∞ P.val x := by
  have c0 := contDiff_coord 0
  have hv : ContDiff ℝ ∞ fun x : Spacetime => P.σ * (x.2 0 - P.e) :=
    contDiff_const.mul (c0.sub contDiff_const)
  have ht : ContDiff ℝ ∞ fun x : Spacetime => x.1 := contDiff_fst
  have hopen : ∀ᶠ x' : Spacetime in 𝓝 x, |x'.1| < P.σ * (x'.2 0 - P.e) :=
    (isOpen_lt (ht.continuous.abs) hv.continuous).mem_nhds hx
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  have hy0 : 0 < Real.sqrt ((P.σ * (x.2 0 - P.e)) ^ 2 - x.1 ^ 2) := (boost_inv P.hσ hx).1
  have hy : ContDiffAt ℝ ∞
      (fun x : Spacetime => Real.sqrt ((P.σ * (x.2 0 - P.e)) ^ 2 - x.1 ^ 2)) x :=
    ((hv.pow 2).sub (ht.pow 2)).contDiffAt.sqrt (Real.sqrt_pos.mp hy0).ne'
  have hs : ContDiffAt ℝ ∞ (fun x : Spacetime =>
      P.σ * (Real.log ((P.σ * (x.2 0 - P.e) - x.1) / (P.σ * (x.2 0 - P.e) + x.1)) / 2)) x := by
    refine contDiffAt_const.mul (ContDiffAt.div_const (ContDiffAt.log
      ((hv.sub ht).contDiffAt.div (hv.add ht).contDiffAt (by linarith)) ?_) _)
    exact (div_pos (by linarith) (by linarith)).ne'
  have hz : ContDiff ℝ ∞ fun x : Spacetime => (x.2 1, x.2 2) :=
    (contDiff_coord 1).prodMk (contDiff_coord 2)
  have hof : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  have hyc : ContDiffAt ℝ ∞ (fun x : Spacetime =>
      ((Real.sqrt ((P.σ * (x.2 0 - P.e)) ^ 2 - x.1 ^ 2) : ℝ) : ℂ)) x := hof.contDiffAt.comp x hy
  have key := ContDiffAt.mul (((P.hG.contDiffAt.comp x hs).mul
    (hof.contDiffAt.comp x (P.hη.contDiffAt.comp x hy))).mul
    (P.hζ.comp hz).contDiffAt) (hyc.inv (by simpa using hy0.ne'))
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [hopen] with x' hx'
  simp only [Packet.val, if_pos hx', Function.comp_apply, div_eq_mul_inv, Pi.inv_apply]

lemma Packet.val_eventually_zero (P : Packet) {x : Spacetime} (hx : x ∉ P.core) :
    P.val =ᶠ[𝓝 x] 0 := by
  filter_upwards [P.isCompact_core.isClosed.isOpen_compl.mem_nhds hx] with x' hx'
  by_contra h
  exact hx' (P.core_of_val_ne h)

/-- The complex test function of a packet is smooth. -/
lemma Packet.contDiff_val (P : Packet) : ContDiff ℝ ∞ P.val := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ P.core
  · exact P.contDiffAt_val (P.core_wedge hx)
  · exact contDiffAt_const.congr_of_eventuallyEq (P.val_eventually_zero hx)

lemma Packet.hasCompactSupport_val (P : Packet) : HasCompactSupport P.val :=
  HasCompactSupport.intro P.isCompact_core fun _ hx => (P.val_eventually_zero hx).self_of_nhds

/-- The real and imaginary parts of `Packet.val` are test functions. -/
theorem Packet.exists_toCT (P : Packet) :
    ∃ F : CTest, ∀ x, F.1.1 x = (P.val x).re ∧ F.2.1 x = (P.val x).im :=
  ⟨(⟨fun x => (P.val x).re, Complex.reCLM.contDiff.comp P.contDiff_val,
      P.hasCompactSupport_val.comp_left (g := Complex.re) rfl⟩,
    ⟨fun x => (P.val x).im, Complex.imCLM.contDiff.comp P.contDiff_val,
      P.hasCompactSupport_val.comp_left (g := Complex.im) rfl⟩), fun _ => ⟨rfl, rfl⟩⟩

/-- The complex test function of a packet. -/
noncomputable def Packet.toCT (P : Packet) : CTest := P.exists_toCT.choose

lemma Packet.toCT_re (P : Packet) (x : Spacetime) : P.toCT.1.1 x = (P.val x).re :=
  (P.exists_toCT.choose_spec x).1

lemma Packet.toCT_im (P : Packet) (x : Spacetime) : P.toCT.2.1 x = (P.val x).im :=
  (P.exists_toCT.choose_spec x).2

lemma Packet.val_bar (P : Packet) (x : Spacetime) : P.bar.val x = conj (P.val x) := by
  by_cases h : |x.1| < P.σ * (x.2 0 - P.e)
  · have h' : |x.1| < P.bar.σ * (x.2 0 - P.bar.e) := h
    simp only [Packet.val]
    rw [if_pos h, if_pos h', map_div₀, map_mul, map_mul, conj_ofReal, conj_ofReal]
    rfl
  · have h' : ¬ |x.1| < P.bar.σ * (x.2 0 - P.bar.e) := h
    simp only [Packet.val]
    rw [if_neg h, if_neg h', map_zero]

/-- Conjugating a packet conjugates its test function. -/
theorem Packet.toCT_bar (P : Packet) : P.bar.toCT = P.toCT.bar := by
  refine Prod.ext (Subtype.ext (funext fun x => ?_)) (Subtype.ext (funext fun x => ?_))
  · change P.bar.toCT.1.1 x = P.toCT.1.1 x
    rw [toCT_re, toCT_re, val_bar, conj_re]
  · change P.bar.toCT.2.1 x = -1 * P.toCT.2.1 x
    rw [toCT_im, toCT_im, val_bar, conj_im, neg_one_mul]

lemma Packet.tsupport_toCT (P : Packet) :
    tsupport P.toCT.1.1 ⊆ P.core ∧ tsupport P.toCT.2.1 ⊆ P.core := by
  constructor <;> refine closure_minimal (fun x hx => P.core_of_val_ne fun h => hx ?_)
    P.isCompact_core.isClosed
  · rw [toCT_re, h]; rfl
  · rw [toCT_im, h]; rfl

/-- A packet with `σ = -1`, `e = 0` is supported in the left wedge. -/
theorem Packet.support_left (P : Packet) (hσ : P.σ = -1) (he : P.e = 0) :
    tsupport P.toCT.1.1 ⊆ leftWedge ∧ tsupport P.toCT.2.1 ⊆ leftWedge := by
  have key : P.core ⊆ leftWedge := fun x hx => by
    have := P.core_wedge hx
    rw [hσ, he] at this
    change x.2 0 < -|x.1|
    linarith
  exact ⟨P.tsupport_toCT.1.trans key, P.tsupport_toCT.2.trans key⟩

/-- A packet with `σ = 1` whose points all lie beyond `d` is supported in `rightWedge d`. -/
theorem Packet.support_right (P : Packet) (hσ : P.σ = 1) {d : ℝ}
    (h : ∀ s ∈ tsupport P.G, ∀ y ∈ tsupport P.η, d < P.e + y * Real.exp (-|s|)) :
    tsupport P.toCT.1.1 ⊆ rightWedge d ∧ tsupport P.toCT.2.1 ⊆ rightWedge d := by
  have key : P.core ⊆ rightWedge d := by
    rintro x ⟨⟨s, y, z⟩, ⟨hs, hy, -⟩, rfl⟩
    have hd := h s hs y hy
    have hy : 0 < y := P.hη0 hy
    have h2 : |(coord P.σ P.e (s, y, z)).1| = y * Real.sinh |s| := by
      simp only [coord, abs_mul, abs_neg, hσ, abs_one, abs_of_pos hy, Real.abs_sinh, one_mul]
    change d + |(coord P.σ P.e (s, y, z)).1| < (coord P.σ P.e (s, y, z)).2 0
    rw [h2]
    simp only [coord, PiLp.toLp_apply, Matrix.cons_val_zero, hσ, one_mul]
    rw [← Real.cosh_abs s]
    have := Real.cosh_sub_sinh |s|
    nlinarith
  exact ⟨P.tsupport_toCT.1.trans key, P.tsupport_toCT.2.trans key⟩

/-- The double integral in boost coordinates is the rapidity profile. -/
lemma Packet.integral_wave (P : Packet) (μ θ : ℝ) (c : ℂ) :
    ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.univ, c * (P.G q.2 * (P.η q.1 : ℂ) *
        cexp (I * ((P.σ * μ * Real.sinh (θ - q.2) : ℝ) : ℂ) * (q.1 : ℂ))) = c * P.wave μ θ := by
  set F : ℝ × ℝ → ℂ := fun q => c * (P.G q.2 * (P.η q.1 : ℂ) *
        cexp (I * ((P.σ * μ * Real.sinh (θ - q.2) : ℝ) : ℂ) * (q.1 : ℂ))) with hF
  have h0 : ∀ q : ℝ × ℝ, q ∉ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) → F q = 0 := by
    intro q hq
    have : P.η q.1 = 0 := by
      by_contra h
      exact hq ⟨P.hη0 (subset_tsupport _ h), Set.mem_univ _⟩
    simp [hF, this]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have hG := P.hG.continuous
  have hη := P.hη.continuous
  have hcont : Continuous F := by rw [hF]; fun_prop
  have hint : Integrable F := by
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (P.hη'.prod P.hG') fun q hq => ?_)
    rw [Set.mem_prod, not_and_or] at hq
    rcases hq with h | h
    · simp [hF, image_eq_zero_of_notMem_tsupport h]
    · simp [hF, image_eq_zero_of_notMem_tsupport h]
  change ∫ q, F q ∂(volume.prod volume) = _
  rw [integral_prod_symm F hint]
  simp only [hF, Packet.wave, lap]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only
  rw [integral_const_mul, ← integral_const_mul (P.G s)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  ring

/-- The planar factor of a packet. -/
noncomputable def Packet.planar (P : Packet) (q : ℝ × ℝ) : ℂ :=
  P.G (P.σ * (Real.log ((P.σ * (q.2 - P.e) - q.1) / (P.σ * (q.2 - P.e) + q.1)) / 2)) *
    (P.η (Real.sqrt ((P.σ * (q.2 - P.e)) ^ 2 - q.1 ^ 2)) : ℂ) /
    (Real.sqrt ((P.σ * (q.2 - P.e)) ^ 2 - q.1 ^ 2) : ℂ)

lemma Packet.val_split (P : Packet) (x : Spacetime) :
    P.val x = (pwedge P.σ P.e).indicator P.planar (x.1, x.2 0) * P.ζ (x.2 1, x.2 2) := by
  unfold Packet.val
  simp only
  by_cases h : |x.1| < P.σ * (x.2 0 - P.e)
  · have h' : (x.1, x.2 0) ∈ pwedge P.σ P.e := h
    rw [if_pos h, Set.indicator_of_mem h', Packet.planar]
    ring
  · have h' : (x.1, x.2 0) ∉ pwedge P.σ P.e := h
    rw [if_neg h, Set.indicator_of_notMem h', zero_mul]

lemma Packet.planar_plane (P : Packet) {q : ℝ × ℝ} (hq : 0 < q.1) :
    (q.1 : ℂ) * P.planar (plane P.σ P.e q) = P.G q.2 * (P.η q.1 : ℂ) := by
  obtain ⟨-, h1, h2⟩ := plane_mem P.hσ P.e hq
  obtain ⟨h3, h4⟩ := boost_coords P.hσ hq h1 h2
  rw [Packet.planar, h3, h4, mul_div_cancel₀]
  exact_mod_cast hq.ne'

/-- The planar integral of a packet against a plane wave. -/
lemma Packet.integral_planar (P : Packet) (μ θ : ℝ) :
    ∫ q in pwedge P.σ P.e,
      cexp (I * ((μ * Real.cosh θ * q.1 + μ * Real.sinh θ * q.2 : ℝ) : ℂ)) * P.planar q =
    cexp (I * ((P.e * μ * Real.sinh θ : ℝ) : ℂ)) * P.wave μ θ := by
  rw [integral_pwedge P.hσ, ← P.integral_wave]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun q hq => ?_
  have hq : 0 < q.1 := hq.1
  have hphase : cexp (I * ((μ * Real.cosh θ * (plane P.σ P.e q).1
      + μ * Real.sinh θ * (plane P.σ P.e q).2 : ℝ) : ℂ)) =
      cexp (I * ((P.e * μ * Real.sinh θ : ℝ) : ℂ)) *
      cexp (I * ((P.σ * μ * Real.sinh (θ - q.2) : ℝ) : ℂ) * (q.1 : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [Real.sinh_sub]
    simp only [plane]
    push_cast
    ring
  rw [hphase]
  linear_combination (cexp (I * ((P.e * μ * Real.sinh θ : ℝ) : ℂ)) *
      cexp (I * ((P.σ * μ * Real.sinh (θ - q.2) : ℝ) : ℂ) * (q.1 : ℂ))) * P.planar_plane hq

/-- The wave function of the complex test function of a packet. -/
lemma Packet.integral_val (P : Packet) {m : ℝ} (hm : 0 < m) (p : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (h : p 0 = -(mu m (p 1, p 2) * Real.sinh θ)) :
    ∫ x : Spacetime, cexp (I * ((dispersion m p * x.1 - ⟪p, x.2⟫_ℝ : ℝ) : ℂ)) * P.val x
      = P.amp m (p 1, p 2) θ := by
  set μ := mu m (p 1, p 2) with hμ
  have h1 : ∀ x : Spacetime,
      cexp (I * ((dispersion m p * x.1 - ⟪p, x.2⟫_ℝ : ℝ) : ℂ)) * P.val x =
      (pwedge P.σ P.e).indicator (fun q =>
        cexp (I * ((μ * Real.cosh θ * q.1 + μ * Real.sinh θ * q.2 : ℝ) : ℂ)) * P.planar q)
        (x.1, x.2 0) * (fun z : ℝ × ℝ => P.ζ z *
          cexp (-(I * ((p 1 * z.1 + p 2 * z.2 : ℝ) : ℂ)))) (x.2 1, x.2 2) := by
    intro x
    have hE : cexp (I * ((dispersion m p * x.1 - ⟪p, x.2⟫_ℝ : ℝ) : ℂ)) =
        cexp (I * ((μ * Real.cosh θ * x.1 + μ * Real.sinh θ * x.2 0 : ℝ) : ℂ)) *
        cexp (-(I * ((p 1 * x.2 1 + p 2 * x.2 2 : ℝ) : ℂ))) := by
      rw [← Complex.exp_add, dispersion_eq hm p θ h, inner3, h]
      congr 1
      push_cast
      ring
    rw [hE, P.val_split, Set.indicator_mul_right]
    ring
  refine (integral_congr_ae (Filter.Eventually.of_forall h1)).trans
    ((integral_split _ (fun z : ℝ × ℝ => P.ζ z *
      cexp (-(I * ((p 1 * z.1 + p 2 * z.2 : ℝ) : ℂ))))).trans ?_)
  rw [integral_indicator (measurableSet_pwedge _ _), P.integral_planar]
  simp only [Packet.amp, zhat]
  ring

/-- The complex one-particle function of a packet is `Packet.amp`. -/
lemma Packet.oneParticle_toCT (P : Packet) {m : ℝ} (hm : 0 < m) (p : EuclideanSpace ℝ (Fin 3))
    (θ : ℝ) (h : p 0 = -(mu m (p 1, p 2) * Real.sinh θ)) :
    oneParticle m P.toCT.1 p + I * oneParticle m P.toCT.2 p = P.amp m (p 1, p 2) θ := by
  rw [← P.integral_val hm p θ h]
  unfold oneParticle
  rw [← integral_const_mul, ← integral_add (integrable_wave_mul m _ p)
    ((integrable_wave_mul m _ p).const_mul I)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [P.toCT_re, P.toCT_im]
  conv_rhs => rw [← Complex.re_add_im (P.val x)]
  ring

/-- The one-particle inner product of two packets is `ampInner`. -/
theorem ctInner_toCT {m : ℝ} (hm : 0 < m) (P P' : Packet) :
    ctInner m P.toCT P'.toCT = ampInner m P P' := by
  obtain ⟨hint, heq⟩ := ctInner_eq hm P.toCT P'.toCT
  rw [heq]
  set Φ : EuclideanSpace ℝ (Fin 3) → ℂ := fun p =>
      conj (oneParticle m P.toCT.1 p + I * oneParticle m P.toCT.2 p) *
        (oneParticle m P'.toCT.1 p + I * oneParticle m P'.toCT.2 p) *
        ((1 / (2 * (2 * Real.pi) ^ 3 * dispersion m p) : ℝ) : ℂ) with hΦ
  have he := volume_preserving_e3.symm e3
  have h1 : Integrable (fun q => Φ (e3.symm q)) :=
    (he.integrable_comp_emb e3.symm.measurableEmbedding).mpr hint
  rw [← he.integral_comp' Φ]
  change ∫ q, Φ (e3.symm q) ∂(volume.prod volume) = _
  rw [integral_prod_symm _ h1]
  unfold ampInner
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp only
  rw [integral_sinh (mu_pos hm k), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only
  set p : EuclideanSpace ℝ (Fin 3) := e3.symm (-(mu m k * Real.sinh θ), k) with hp
  have hp' : e3 p = (-(mu m k * Real.sinh θ), k) := e3.apply_symm_apply _
  rw [e3_apply] at hp'
  have hk : (p 1, p 2) = k := congrArg Prod.snd hp'
  have h0 : p 0 = -(mu m (p 1, p 2) * Real.sinh θ) := by rw [hk]; exact congrArg Prod.fst hp'
  rw [hΦ]
  simp only
  rw [P.oneParticle_toCT hm p θ h0, P'.oneParticle_toCT hm p θ h0, dispersion_eq hm p θ h0, hk]
  have hw : (((mu m k * Real.cosh θ : ℝ) : ℂ)) *
      ((1 / (2 * (2 * Real.pi) ^ 3 * (mu m k * Real.cosh θ)) : ℝ) : ℂ) =
      ((1 / (2 * (2 * Real.pi) ^ 3) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    have h3 := (mu_pos hm k).ne'
    have h4 := (Real.cosh_pos θ).ne'
    field_simp
  linear_combination (conj (P.amp m k θ) * P'.amp m k θ) * hw

end N16
