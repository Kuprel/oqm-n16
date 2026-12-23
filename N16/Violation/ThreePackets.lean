import N16.Violation.Packet

/-!
# The three packet families

`packA`, `packB`, `packC` are the packets `A`, `B` and the conjugate `C̄` of `C`, with the scale
`Y ≥ 1`, packet width `τ`, and boost frequency `p = m Y`.

Paper: Section 5.
-/

open scoped ComplexConjugate ContDiff
open VacuumBellSeparation Complex MeasureTheory

namespace N16

/-- A smooth cutoff: `1` on `[-1,1]`, `0` off `(-2,2)`. -/
noncomputable def cut : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- A bump around `1`, positive exactly on `(1/2, 3/2)`. -/
noncomputable def eta0 : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- An even bump. -/
noncomputable def beta0 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The transverse profile, which has charge one under rotations by a right angle. -/
noncomputable def zeta0 (z : ℝ × ℝ) : ℂ := ((z.1 : ℂ) + I * z.2) * (beta0 z.1 : ℂ) * (beta0 z.2 : ℂ)

/-- The Gaussian `exp(-z²/(2τ²))`. -/
noncomputable def gss (τ : ℝ) (z : ℂ) : ℂ := cexp (-(z ^ 2) / (2 * (τ : ℂ) ^ 2))

lemma contDiff_ofReal' : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff

lemma contDiff_zeta0 : ContDiff ℝ ∞ zeta0 := by
  unfold zeta0
  refine ContDiff.mul (ContDiff.mul (ContDiff.add ?_ (contDiff_const.mul ?_)) ?_) ?_
  · exact contDiff_ofReal'.comp contDiff_fst
  · exact contDiff_ofReal'.comp contDiff_snd
  · exact contDiff_ofReal'.comp (beta0.contDiff.comp contDiff_fst)
  · exact contDiff_ofReal'.comp (beta0.contDiff.comp contDiff_snd)

lemma hasCompactSupport_zeta0 : HasCompactSupport zeta0 := by
  refine HasCompactSupport.intro ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) fun z hz => ?_
  have key : ∀ t : ℝ, t ∉ Set.Icc (-1 : ℝ) 1 → beta0 t = 0 := fun t ht => by
    refine beta0.zero_of_le_dist ?_
    simp only [beta0, Real.dist_eq, sub_zero]
    by_contra h
    exact ht (abs_le.mp (not_le.mp h).le)
  rw [Set.mem_prod, not_and_or] at hz
  rcases hz with h | h <;> simp [zeta0, key _ h]

/-- A cut Gaussian packet `χ(s/L) g(s+ic) e^{iqs}`. -/
noncomputable def gpack (τ c q L : ℝ) (s : ℝ) : ℂ :=
  (cut (s / L) : ℂ) * gss τ (s + I * c) * cexp (I * ((q * s : ℝ) : ℂ))

lemma contDiff_gpack (τ c q L : ℝ) : ContDiff ℝ ∞ (gpack τ c q L) := by
  unfold gpack gss
  refine ContDiff.mul (ContDiff.mul ?_ ?_) ?_
  · exact contDiff_ofReal'.comp (cut.contDiff.comp (contDiff_id.div_const L))
  · refine ContDiff.cexp ?_
    exact (((contDiff_ofReal'.add contDiff_const).pow 2).neg).div_const _
  · exact (contDiff_const.mul (contDiff_ofReal'.comp (contDiff_const.mul contDiff_id))).cexp

lemma cut_eq_zero {t : ℝ} (ht : 2 ≤ |t|) : cut t = 0 :=
  cut.zero_of_le_dist (by simpa [cut, Real.dist_eq] using ht)

lemma hasCompactSupport_gpack (τ c q : ℝ) {L : ℝ} (hL : 0 < L) :
    HasCompactSupport (gpack τ c q L) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * L)) (b := 2 * L)) fun s hs => ?_
  have : cut (s / L) = 0 := by
    refine cut_eq_zero ?_
    rw [abs_div, abs_of_pos hL, le_div_iff₀ hL]
    by_contra h
    exact hs (abs_le.mp (not_le.mp h).le)
  simp [gpack, this]

/-- The radial profile at scale `Y`. -/
noncomputable def etaY (Y y : ℝ) : ℝ := eta0 (y / Y)

lemma etaY_eq_zero {Y y : ℝ} (hY : 0 < Y) (h : y ∉ Set.Icc (Y / 2) (3 * Y / 2)) : etaY Y y = 0 := by
  refine eta0.zero_of_le_dist ?_
  simp only [eta0, Real.dist_eq]
  by_contra hc
  have hc := abs_lt.mp (not_le.mp hc)
  refine h ⟨?_, ?_⟩
  · have := (lt_div_iff₀ hY).mp (by linarith [hc.1] : (1 / 2 : ℝ) < y / Y); linarith
  · have := (div_lt_iff₀ hY).mp (by linarith [hc.2] : y / Y < (3 / 2 : ℝ)); linarith

lemma tsupport_etaY {Y : ℝ} (hY : 0 < Y) : tsupport (etaY Y) ⊆ Set.Icc (Y / 2) (3 * Y / 2) :=
  closure_minimal (fun y hy => by by_contra h; exact hy (etaY_eq_zero hY h)) isClosed_Icc

lemma contDiff_etaY (Y : ℝ) : ContDiff ℝ ∞ (etaY Y) := eta0.contDiff.comp (contDiff_id.div_const Y)

lemma hasCompactSupport_etaY {Y : ℝ} (hY : 0 < Y) : HasCompactSupport (etaY Y) :=
  HasCompactSupport.intro isCompact_Icc fun _ h => etaY_eq_zero hY h

lemma etaY_pos_supp {Y : ℝ} (hY : 0 < Y) : tsupport (etaY Y) ⊆ Set.Ioi 0 := fun y hy => by
  have := (tsupport_etaY hY hy).1
  simp only [Set.mem_Ioi]; linarith

/-- The scale `Y = n + 1`. -/
noncomputable def scale (n : ℕ) : ℝ := n + 1

lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
lemma one_le_scale (n : ℕ) : 1 ≤ scale n := by unfold scale; linarith [n.cast_nonneg (α := ℝ)]

/-- The cutoff length of the packet `C'`. -/
noncomputable def slowLen (n : ℕ) : ℝ := (1 + Real.log (scale n)) / 4

lemma slowLen_pos (n : ℕ) : 0 < slowLen n := by
  have := Real.log_nonneg (one_le_scale n); unfold slowLen; linarith

/-- Alice's packet `A`, in the left wedge. -/
noncomputable def packA (m τ : ℝ) (n : ℕ) : Packet where
  σ := -1
  hσ := Or.inr rfl
  e := 0
  G := gpack τ 0 (m * scale n) (scale n)
  hG := contDiff_gpack _ _ _ _
  hG' := hasCompactSupport_gpack _ _ _ (scale_pos n)
  η := etaY (scale n)
  hη := contDiff_etaY _
  hη' := hasCompactSupport_etaY (scale_pos n)
  hη0 := etaY_pos_supp (scale_pos n)
  ζ := zeta0
  hζ := contDiff_zeta0
  hζ' := hasCompactSupport_zeta0

/-- Bob's packet `B`, around the edge `x¹ = d`. -/
noncomputable def packB (m d τ : ℝ) (n : ℕ) : Packet where
  σ := 1
  hσ := Or.inl rfl
  e := d
  G := gpack τ Real.pi (-(m * scale n)) (scale n)
  hG := contDiff_gpack _ _ _ _
  hG' := hasCompactSupport_gpack _ _ _ (scale_pos n)
  η := etaY (scale n)
  hη := contDiff_etaY _
  hη' := hasCompactSupport_etaY (scale_pos n)
  hη0 := etaY_pos_supp (scale_pos n)
  ζ := fun z => conj (zeta0 z)
  hζ := Complex.conjCLE.contDiff.comp contDiff_zeta0
  hζ' := hasCompactSupport_zeta0.comp_left (g := conj) (map_zero _)

/-- The conjugate `C'` of Bob's packet `C`, around the edge `x¹ = 0` but cut to stay beyond `d`. -/
noncomputable def packC (m τ : ℝ) (n : ℕ) : Packet where
  σ := 1
  hσ := Or.inl rfl
  e := 0
  G := gpack τ Real.pi (m * scale n) (slowLen n)
  hG := contDiff_gpack _ _ _ _
  hG' := hasCompactSupport_gpack _ _ _ (slowLen_pos n)
  η := etaY (scale n)
  hη := contDiff_etaY _
  hη' := hasCompactSupport_etaY (scale_pos n)
  hη0 := etaY_pos_supp (scale_pos n)
  ζ := zeta0
  hζ := contDiff_zeta0
  hζ' := hasCompactSupport_zeta0

/-- The small parameter `ε = e^{-π m Y}`. -/
noncomputable def small (m : ℝ) (n : ℕ) : ℝ := Real.exp (-(Real.pi * (m * scale n)))

end N16
