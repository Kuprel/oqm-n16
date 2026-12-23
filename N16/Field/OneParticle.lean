import N16.Field.TestFunctions

/-!
# The one-particle space

The one-particle function `κF` is the Fourier transform of a Schwartz function restricted to the
mass shell, so it decays quadratically and is square integrable for the invariant measure. This
gives a map into a complex inner product space which realises `oneParticleInner`.

Paper: Section 2.
-/

open scoped ComplexConjugate ContDiff InnerProductSpace FourierTransform SchwartzMap
open VacuumBellSeparation MeasureTheory

namespace N16

namespace OneP

/-- Spacetime with its Euclidean inner product. -/
abbrev V4 : Type := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))

/-- The point `(-ω(p), p) / 2π` of the mass shell. -/
noncomputable def shell (m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : V4 :=
  WithLp.toLp 2 (-(dispersion m p) / (2 * Real.pi), (1 / (2 * Real.pi)) • p)

theorem continuous_dispersion (m : ℝ) : Continuous (dispersion m) := by
  unfold dispersion; fun_prop

theorem continuous_shell (m : ℝ) : Continuous (shell m) := by
  have := continuous_dispersion m
  unfold shell
  fun_prop

/-- The one-particle function is a Schwartz function restricted to the mass shell. -/
theorem oneParticle_eq (m : ℝ) (F : RealTestFunction) :
    ∃ f : 𝓢(V4, ℂ), ∀ p, oneParticle m F p = f (shell m p) := by
  have h1 : HasCompactSupport (fun x : V4 => ((F.1 (WithLp.ofLp x) : ℝ) : ℂ)) :=
    (F.2.2.comp_homeomorph
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin 3))).toHomeomorph).comp_left
      (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  have h2 : ContDiff ℝ ∞ (fun x : V4 => ((F.1 (WithLp.ofLp x) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (F.2.1.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin 3))).contDiff)
  refine ⟨𝓕 (h1.toSchwartzMap h2), fun p => ?_⟩
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  unfold oneParticle
  rw [← (WithLp.volume_preserving_ofLp ℝ (EuclideanSpace ℝ (Fin 3))).integral_comp
    (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))).symm.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have : -2 * Real.pi * ⟪x, shell m p⟫_ℝ
      = dispersion m p * (WithLp.ofLp x).1 - ⟪p, (WithLp.ofLp x).2⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    simp only [shell, inner_smul_right, real_inner_comm p]
    simp
    field_simp
    ring
  simp only [HasCompactSupport.toSchwartzMap_toFun, smul_eq_mul, this]
  congr 2
  exact mul_comm _ _

theorem norm_le_shell (m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    1 + ‖p‖ ≤ 2 * Real.pi * (1 + ‖shell m p‖) := by
  have hpi := Real.pi_gt_three
  have h : ‖(1 / (2 * Real.pi)) • p‖ ≤ ‖shell m p‖ := WithLp.norm_snd_le (x := shell m p)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h
  have h2 : ‖p‖ = 2 * Real.pi * (1 / (2 * Real.pi) * ‖p‖) := by field_simp
  nlinarith [norm_nonneg p]

/-- The one-particle function decays quadratically. -/
theorem oneParticle_decay (m : ℝ) (F : RealTestFunction) :
    ∃ C : ℝ, ∀ p, ‖oneParticle m F p‖ ≤ C * (1 + ‖p‖) ^ (-2 : ℝ) := by
  obtain ⟨f, hf⟩ := oneParticle_eq m F
  have h := f.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2, 0)) (k := 2) (n := 0) le_rfl le_rfl
  set B := 2 ^ 2 * ((Finset.Iic (2, 0)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) f with hB
  refine ⟨(2 * Real.pi) ^ 2 * B, fun p => ?_⟩
  have h1 := h (shell m p)
  rw [norm_iteratedFDeriv_zero] at h1
  have h2 := norm_le_shell m p
  have h3 : 0 < 1 + ‖p‖ := by positivity
  have hpi := Real.pi_pos
  rw [hf, Real.rpow_neg h3.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  norm_cast
  calc ‖f (shell m p)‖ * (1 + ‖p‖) ^ 2
      ≤ ‖f (shell m p)‖ * (2 * Real.pi * (1 + ‖shell m p‖)) ^ 2 := by gcongr
    _ = (2 * Real.pi) ^ 2 * ((1 + ‖shell m p‖) ^ 2 * ‖f (shell m p)‖) := by ring
    _ ≤ (2 * Real.pi) ^ 2 * B := by gcongr

theorem continuous_oneParticle (m : ℝ) (F : RealTestFunction) : Continuous (oneParticle m F) := by
  obtain ⟨f, hf⟩ := oneParticle_eq m F
  rw [funext hf]
  exact f.continuous.comp (continuous_shell m)

/-- The density of the invariant measure. -/
noncomputable def dens (m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / (2 * (2 * Real.pi) ^ 3 * dispersion m p)

theorem dispersion_ge {m : ℝ} (_hm : 0 < m) (p : EuclideanSpace ℝ (Fin 3)) :
    m ≤ dispersion m p :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])

theorem dens_nonneg {m : ℝ} (hm : 0 < m) (p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ dens m p := by
  have := hm.trans_le (dispersion_ge hm p)
  unfold dens; positivity

theorem dens_le {m : ℝ} (hm : 0 < m) (p : EuclideanSpace ℝ (Fin 3)) :
    dens m p ≤ 1 / (2 * (2 * Real.pi) ^ 3 * m) := by
  have := dispersion_ge hm p
  have := Real.pi_pos
  unfold dens; gcongr

theorem continuous_dens {m : ℝ} (hm : 0 < m) : Continuous (dens m) := by
  have := continuous_dispersion m
  have hp := Real.pi_pos
  unfold dens
  refine continuous_const.div (by fun_prop) fun p => ?_
  have := hm.trans_le (dispersion_ge hm p)
  positivity

theorem oneParticle_memLp {m : ℝ} (hm : 0 < m) (F : RealTestFunction) :
    MemLp (fun p => ((Real.sqrt (dens m p) : ℝ) : ℂ) * oneParticle m F p) 2 volume := by
  have hc : Continuous fun p => ((Real.sqrt (dens m p) : ℝ) : ℂ) * oneParticle m F p :=
    (Complex.continuous_ofReal.comp (continuous_dens hm).sqrt).mul (continuous_oneParticle m F)
  obtain ⟨C, hC⟩ := oneParticle_decay m F
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_
  have hi : Integrable (fun p : EuclideanSpace ℝ (Fin 3) => (1 + ‖p‖) ^ (-4 : ℝ)) volume :=
    integrable_one_add_norm (by simp; norm_num)
  refine (hi.const_mul (1 / (2 * (2 * Real.pi) ^ 3 * m) * C ^ 2)).mono'
    (hc.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  have h4 : ((1 + ‖p‖) ^ (-2 : ℝ)) ^ 2 = (1 + ‖p‖) ^ (-4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [Real.norm_of_nonneg (by positivity), norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (dens_nonneg hm p), mul_assoc, ← h4, ← mul_pow]
  gcongr
  · exact dens_le hm p
  · exact hC p

/-- The one-particle Hilbert space. -/
abbrev OneParticleSpace : Type := Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))

/-- The one-particle vector of a test function. -/
noncomputable def kap {m : ℝ} (hm : 0 < m) (F : RealTestFunction) : OneParticleSpace :=
  (oneParticle_memLp hm F).toLp _

theorem inner_kap_ae {m : ℝ} (hm : 0 < m) (F G : RealTestFunction) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin 3), ⟪kap hm F p, kap hm G p⟫_ℂ =
      conj (oneParticle m F p) * oneParticle m G p *
        ((1 / (2 * (2 * Real.pi) ^ 3 * dispersion m p) : ℝ) : ℂ) := by
  filter_upwards [(oneParticle_memLp hm F).coeFn_toLp, (oneParticle_memLp hm G).coeFn_toLp]
    with p h1 h2
  rw [kap, kap, h1, h2]
  have h3 : ((Real.sqrt (dens m p) : ℝ) : ℂ) * ((Real.sqrt (dens m p) : ℝ) : ℂ)
      = ((dens m p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (dens_nonneg hm p)]
  change _ = _ * ((dens m p : ℝ) : ℂ)
  rw [← h3]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem inner_kap {m : ℝ} (hm : 0 < m) (F G : RealTestFunction) :
    ⟪kap hm F, kap hm G⟫_ℂ = oneParticleInner m F G := by
  rw [L2.inner_def]
  exact integral_congr_ae (inner_kap_ae hm F G)

theorem integrable_oneParticle (m : ℝ) (F : RealTestFunction) (p : EuclideanSpace ℝ (Fin 3)) :
    Integrable fun x : Spacetime =>
      Complex.exp (Complex.I * ((dispersion m p * x.1 - ⟪p, x.2⟫_ℝ : ℝ) : ℂ)) * (F.1 x : ℂ) := by
  have hc : Continuous F.1 := F.2.1.continuous
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  exact (F.2.2.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).mul_left

theorem oneParticle_add (m : ℝ) (F G : RealTestFunction) (p : EuclideanSpace ℝ (Fin 3)) :
    oneParticle m (F + G) p = oneParticle m F p + oneParticle m G p := by
  unfold oneParticle
  rw [← integral_add (integrable_oneParticle m F p) (integrable_oneParticle m G p)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have : (F + G).1 x = F.1 x + G.1 x := rfl
  simp only [this, Complex.ofReal_add, mul_add]

theorem kap_add {m : ℝ} (hm : 0 < m) (F G : RealTestFunction) :
    kap hm (F + G) = kap hm F + kap hm G := by
  rw [kap, kap, kap, ← MemLp.toLp_add]
  congr 1
  funext p
  simp [oneParticle_add, mul_add]

theorem kap_smul {m : ℝ} (hm : 0 < m) (c : ℝ) (F : RealTestFunction) :
    kap hm (rsmul c F) = (c : ℂ) • kap hm F := by
  rw [kap, kap, ← MemLp.toLp_const_smul]
  congr 1
  funext p
  have h : oneParticle m (rsmul c F) p = (c : ℂ) * oneParticle m F p := by
    unfold oneParticle
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have : (rsmul c F).1 x = c * F.1 x := rfl
    simp only [this, Complex.ofReal_mul]
    ring
  simp only [h, Pi.smul_apply, smul_eq_mul]
  ring

end OneP

open OneP

/-- The integrand of the one-particle inner product is integrable. -/
theorem integrable_oneParticle_mul {m : ℝ} (hm : 0 < m) (F G : RealTestFunction) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) => conj (oneParticle m F p) * oneParticle m G p *
      ((1 / (2 * (2 * Real.pi) ^ 3 * dispersion m p) : ℝ) : ℂ)) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (kap hm F) (kap hm G)).congr ?_
  filter_upwards [inner_kap_ae hm F G] with p hp using hp

/-- The one-particle inner product comes from a real-linear map into a complex inner product
space. -/
theorem oneParticle_map {m : ℝ} (hm : 0 < m) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (κ : RealTestFunction → K),
      (∀ F G, κ (F + G) = κ F + κ G) ∧ (∀ (c : ℝ) F, κ (rsmul c F) = (c : ℂ) • κ F) ∧
      ∀ F G, ⟪κ F, κ G⟫_ℂ = oneParticleInner m F G :=
  ⟨OneParticleSpace, inferInstance, inferInstance, kap hm, kap_add hm, kap_smul hm, inner_kap hm⟩

end N16
