import ResidueVariance.Model

/-! # The uniform law on `[0, 1)` -/

open Finset MeasureTheory ProbabilityTheory

namespace ResidueVariance

/-- The uniform law on `[0, 1)`. -/
noncomputable abbrev unifI : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)

instance : IsProbabilityMeasure unifI := ⟨by simp [unifI]⟩

lemma integral_unifI {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x, f x ∂unifI = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, unifI, integral_Ico_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]

lemma ch_eq_fourier (k : ℤ) (x : ℝ) : ch k x = AddCircle.fourier (-k) (x : AddCircle ((1 : ℝ) - 0)) := by
  rw [AddCircle.fourier_coe_apply]; unfold ch; congr 1; push_cast; ring

lemma coef_unifI (k : ℤ) (hk : k ≠ 0) : ∫ x, ch k x ∂unifI = 0 := by
  rw [integral_unifI]
  have hc : (-(2 * Real.pi * Complex.I * k) : ℂ) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero Complex.two_pi_I_ne_zero (by exact_mod_cast hk))
  have h1 : ∀ x : ℝ, ch k x = Complex.exp (-(2 * Real.pi * Complex.I * k) * x) := fun x => by
    unfold ch; congr 1; ring
  simp only [h1]
  rw [integral_exp_mul_complex hc, ← h1, ← h1]
  have h2 : ch k (1 : ℝ) = 1 := by simpa using ch_int k 1
  have h3 : ch k (0 : ℝ) = 1 := by simpa using ch_int k 0
  rw [h2, h3, sub_self, zero_div]

lemma parseval_unifI (φ : ℝ → ℝ) (hφ : Measurable φ) (hb : ∃ B, ∀ x, |φ x| ≤ B)
    (h0 : ∫ x, φ x ∂unifI = 0) :
    HasSum (fun k : ({0}ᶜ : Set ℤ) => ‖∫ x, (φ x : ℂ) * ch k x ∂unifI‖ ^ 2)
      (∫ x, φ x ^ 2 ∂unifI) := by
  obtain ⟨B, hB⟩ := hb
  have hm : MemLp (fun x => (φ x : ℂ)) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    MemLp.of_bound (Complex.measurable_ofReal.comp hφ).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => by rw [Complex.norm_real]; exact hB x)
  have h := AddCircle.hasSum_sq_fourierCoeffOn (zero_lt_one' ℝ) hm
  have h1 : ∀ k : ℤ, AddCircle.fourierCoeffOn (zero_lt_one' ℝ) (fun x => (φ x : ℂ)) k =
      ∫ x, (φ x : ℂ) * ch k x ∂unifI := by
    intro k
    rw [AddCircle.fourierCoeffOn_eq_integral, integral_unifI]
    simp only [sub_zero, div_one, one_smul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [smul_eq_mul]
    rw [mul_comm]
    congr 1
    have := ch_eq_fourier k x
    exact this.symm
  have h2 : ((1 : ℝ) - 0)⁻¹ • ∫ x in (0 : ℝ)..1, ‖(φ x : ℂ)‖ ^ 2 = ∫ x, φ x ^ 2 ∂unifI := by
    rw [integral_unifI]
    simp [Complex.norm_real, sq_abs]
  rw [h2] at h
  simp only [h1] at h
  refine (hasSum_subtype_iff_of_support_subset ?_).2 h
  intro k hk
  rw [Set.mem_compl_singleton_iff]
  rintro rfl
  apply hk
  have h3 : ∀ x, (φ x : ℂ) * ch 0 x = φ x := fun x => by simp [ch]
  simp only [h3]
  rw [integral_complex_ofReal, h0]; simp

instance factOne : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- Fourier coefficients determine a finite measure on the circle. -/
lemma circle_ext (μ ν : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ k : ℤ, ∫ x, AddCircle.fourier k x ∂μ = ∫ x, AddCircle.fourier k x ∂ν) : μ = ν := by
  have hint : ∀ (ρ : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ρ]
      (f : C(AddCircle (1 : ℝ), ℂ)), Integrable f ρ := fun ρ _ f =>
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall f.norm_coe_le_norm)
  have hbd : ∀ (ρ : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ρ]
      (f : C(AddCircle (1 : ℝ), ℂ)), ‖∫ x, f x ∂ρ‖ ≤ ‖f‖ := fun ρ _ f => by
    have := norm_integral_le_of_norm_le_const (μ := ρ)
      (Filter.Eventually.of_forall f.norm_coe_le_norm)
    simpa using this
  let L : C(AddCircle (1 : ℝ), ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f x ∂μ - ∫ x, f x ∂ν
      map_add' := fun f g => by
        simp only [add_apply]
        rw [integral_add (hint μ f) (hint μ g), integral_add (hint ν f) (hint ν g)]; ring
      map_smul' := fun c f => by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [integral_const_mul, integral_const_mul]; ring }
  let L' := L.mkContinuous 2 fun f => (norm_sub_le _ _).trans (by linarith [hbd μ f, hbd ν f])
  have hker : (⊤ : Submodule ℂ C(AddCircle (1 : ℝ), ℂ)) ≤ LinearMap.ker (L' : _ →ₗ[ℂ] ℂ) := by
    rw [← AddCircle.span_fourier_closure_eq_top]
    refine Submodule.topologicalClosure_minimal _ ?_ L'.isClosed_ker
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact sub_eq_zero.2 (h k)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨fun x => (f x : ℂ), by fun_prop⟩
  have hF : ∫ x, F x ∂μ - ∫ x, F x ∂ν = 0 := hker (Submodule.mem_top (x := F))
  have h2 : ((∫ x, f x ∂μ : ℝ) : ℂ) = ((∫ x, f x ∂ν : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]; exact sub_eq_zero.1 hF
  exact_mod_cast h2

lemma unique_unifI (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ x ∂ν, x ∈ Set.Ico (0 : ℝ) 1) (hc : ∀ k ∈ ({0}ᶜ : Set ℤ), ∫ x, ch k x ∂ν = 0) :
    ν = unifI := by
  have hcm : Measurable ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.measurable_mk'
  let s : AddCircle (1 : ℝ) → ℝ := fun y => (AddCircle.measurableEquivIco (1 : ℝ) 0 y : ℝ)
  have hsm : Measurable s := measurable_subtypeVal.comp (MeasurableEquiv.measurable _)
  have hback : ∀ (ρ : Measure ℝ), (∀ᵐ x ∂ρ, x ∈ Set.Ico (0 : ℝ) 1) →
      (ρ.map ((↑) : ℝ → AddCircle (1 : ℝ))).map s = ρ := by
    intro ρ hρ
    rw [Measure.map_map hsm hcm]
    conv_rhs => rw [← Measure.map_id (μ := ρ)]
    refine Measure.map_congr ?_
    filter_upwards [hρ] with x hx
    have hx' : x ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using hx
    exact AddCircle.equivIco_coe_of_mem hx'
  have hsu : ∀ᵐ x ∂unifI, x ∈ Set.Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
  rw [← hback ν hs, ← hback unifI hsu]
  congr 1
  have := probMap (μ := ν) hcm
  have := probMap (μ := unifI) hcm
  refine circle_ext _ _ fun k => ?_
  rw [integral_map hcm.aemeasurable (AddCircle.fourier k).continuous.aestronglyMeasurable,
    integral_map hcm.aemeasurable (AddCircle.fourier k).continuous.aestronglyMeasurable]
  have e : ∀ x : ℝ, AddCircle.fourier k (x : AddCircle (1 : ℝ)) = ch (-k) x := fun x => by
    rw [AddCircle.fourier_coe_apply]; unfold ch; congr 1; push_cast; ring
  simp only [e]
  by_cases hk : k = 0
  · subst hk
    have h0 : ∀ x, ch 0 x = 1 := fun x => by simp [ch]
    simp only [neg_zero, h0, integral_const, probReal_univ]
  · rw [hc (-k) (by simpa using hk), coef_unifI (-k) (by simpa using hk)]

theorem intervalModel : Model unifI ({0}ᶜ) (Set.Ico (0 : ℝ) 1) where
  prob := inferInstance
  meas := measurableSet_Ico
  subset := subset_rfl
  supp := ae_restrict_mem measurableSet_Ico
  coef k hk := coef_unifI k hk
  parseval φ hφ hb h0 := parseval_unifI φ hφ hb h0
  unique ν hν hs hc := by have := hν; exact unique_unifI ν hs hc

lemma unifI_zero : unifI.real {0} = 0 := by simp [Measure.real, unifI]

lemma unifI_mean : ∫ x, x ∂unifI = (1 - 0) / 2 := by
  rw [integral_unifI, integral_id]; norm_num

end ResidueVariance
