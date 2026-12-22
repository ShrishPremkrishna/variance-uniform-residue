import ResidueVariance.Flip

/-! # Fourier coefficients of the sum, and what reflection does to them -/

open Finset MeasureTheory ProbabilityTheory

namespace ResidueVariance

/-- The character `x ↦ exp (-2πikx)`. -/
noncomputable def ch (k : ℤ) (x : ℝ) : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * k * x))

lemma ch_continuous (k : ℤ) : Continuous (ch k) := by unfold ch; fun_prop

lemma ch_measurable (k : ℤ) : Measurable (ch k) := (ch_continuous k).measurable

lemma ch_eq (k : ℤ) (x : ℝ) :
    ch k x = ⟨Real.cos (2 * Real.pi * k * x), -Real.sin (2 * Real.pi * k * x)⟩ := by
  have : -(2 * Real.pi * Complex.I * k * x : ℂ) = ((-(2 * Real.pi * k * x) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [ch, this]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]

lemma ch_norm (k : ℤ) (x : ℝ) : ‖ch k x‖ = 1 := by
  have : -(2 * Real.pi * Complex.I * k * x : ℂ) = ((-(2 * Real.pi * k * x) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [ch, this, Complex.norm_exp_ofReal_mul_I]

lemma ch_add (k : ℤ) (x y : ℝ) : ch k (x + y) = ch k x * ch k y := by
  unfold ch; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ch_int (k m : ℤ) : ch k m = 1 := by
  unfold ch
  rw [Complex.exp_eq_one_iff]
  exact ⟨-(k * m), by push_cast; ring⟩

lemma ch_fract (k : ℤ) (x : ℝ) : ch k (Int.fract x) = ch k x := by
  have := ch_add k (Int.fract x) ⌊x⌋
  rw [Int.fract_add_floor, ch_int, mul_one] at this
  exact this.symm

lemma ch_sum {ι : Type*} (k : ℤ) (s : Finset ι) (x : ι → ℝ) :
    ch k (∑ i ∈ s, x i) = ∏ i ∈ s, ch k (x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [ch]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, ch_add, ih]

lemma ch_reflect (k : ℤ) (x : ℝ) : ch k (1 - x) = (starRingEnd ℂ) (ch k x) := by
  have h1 : ch k (1 - x) = ch k (-x) := by
    have := ch_add k (-x) (1 : ℤ)
    rw [ch_int, mul_one] at this
    rw [← this]; congr 1; push_cast; ring
  rw [h1, ch_eq, ch_eq]
  apply Complex.ext
  · simp only [Complex.conj_re]; rw [mul_neg, Real.cos_neg]
  · simp only [Complex.conj_im]; rw [mul_neg, Real.sin_neg]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

lemma probMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

lemma abs_sub_le' (a b : ℝ) : |a - b| ≤ |a| + |b| := norm_sub_le a b

/-- A bounded measurable function is integrable. -/
lemma integrable_of_bdd {E : Type*} [NormedAddCommGroup E] {f : Ω → E}
    (hf : AEStronglyMeasurable f P) (B : ℝ) (hB : ∀ ω, ‖f ω‖ ≤ B) : Integrable f P :=
  Integrable.of_bound hf B (Filter.Eventually.of_forall hB)

/-- The factor of index `j` in the `i`th term of a Fourier coefficient. -/
noncomputable def fac (k : ℤ) (i j : Fin n) (x : ℝ) : ℂ :=
  if j = i then ((x - 1 / 2 : ℝ) : ℂ) * ch k x else ch k x

lemma fac_measurable (k : ℤ) (i j : Fin n) : Measurable (fac k i j) := by
  unfold fac
  split_ifs
  · exact (Complex.measurable_ofReal.comp (measurable_id.sub_const _)).mul (ch_measurable k)
  · exact ch_measurable k

lemma sum_fac (k : ℤ) (x : Fin n → ℝ) :
    ((∑ i, x i - n / 2 : ℝ) : ℂ) * ch k (∑ i, x i) = ∑ i, ∏ j, fac k i j (x j) := by
  have h1 : ∀ i, ∏ j, fac k i j (x j) = ((x i - 1 / 2 : ℝ) : ℂ) * ∏ j, ch k (x j) := by
    intro i
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j => ch k (x j)) (mem_univ i)]
    rw [fac, ite_eq_left rfl, mul_assoc]
    congr 2
    exact prod_congr rfl fun j hj => by rw [fac, ite_eq_right (ne_of_mem_erase hj)]
  simp only [h1, ← sum_mul, ch_sum]
  congr 1
  rw [← Complex.ofReal_sum, sum_sub_distrib]
  simp; ring

lemma measurable_total {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) : Measurable (total X) := by
  unfold total; exact Finset.measurable_fun_sum _ fun i _ => hX i

omit [MeasurableSpace Ω] in
lemma total_mem {X : Fin n → Ω → ℝ} (h : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) :
    total X ω ∈ Set.Icc (0 : ℝ) n := by
  constructor
  · exact sum_nonneg fun i _ => (h i ω).1
  · have : total X ω ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ => (h i ω).2
    simpa using this

/-- The coefficient of `S - n/2` at frequency `k` is a sum of products. -/
lemma coef_total {X : Fin n → Ω → ℝ} (h : Admissible P X) (k : ℤ) :
    ∫ ω, ((total X ω - n / 2 : ℝ) : ℂ) * ch k (total X ω) ∂P =
      ∑ i, ∏ j, ∫ ω, fac k i j (X j ω) ∂P := by
  have h1 : ∀ ω, ((total X ω - n / 2 : ℝ) : ℂ) * ch k (total X ω) = ∑ i, ∏ j, fac k i j (X j ω) :=
    fun ω => sum_fac k fun i => X i ω
  simp only [h1]
  have hb : ∀ i j ω, ‖fac k i j (X j ω)‖ ≤ 1 := by
    intro i j ω
    unfold fac
    split_ifs
    · rw [norm_mul, ch_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have := h.mem j ω
      constructor <;> linarith [this.1, this.2]
    · rw [ch_norm]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    exact h.independent.integral_fun_prod_comp (fun j => (h.measurable j).aemeasurable)
      fun j => (fac_measurable k i j).aestronglyMeasurable
  · intro i _
    refine integrable_of_bdd ?_ 1 fun ω => ?_
    · exact (Finset.measurable_fun_prod _ fun j _ =>
        (fac_measurable k i j).comp (h.measurable j)).aestronglyMeasurable
    · rw [norm_prod]; exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hb i j ω

omit [IsProbabilityMeasure P] in
lemma ch_total {X : Fin n → Ω → ℝ} (h : Admissible P X) (k : ℤ) :
    ∫ ω, ch k (total X ω) ∂P = ∏ j, ∫ ω, ch k (X j ω) ∂P := by
  have h1 : ∀ ω, ch k (total X ω) = ∏ j, ch k (X j ω) := fun ω => ch_sum k univ fun i => X i ω
  simp only [h1]
  exact h.independent.integral_fun_prod_comp (fun j => (h.measurable j).aemeasurable)
    fun j => (ch_measurable k).aestronglyMeasurable

/-- The variables after some of them are reflected. -/
noncomputable def flip (e : Fin n → Bool) (X : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  refl (e i) (X i ω)

lemma refl_measurable (b : Bool) : Measurable (refl b) := by
  cases b
  · have h : Measurable fun x : ℝ => 1 - x := measurable_const.sub measurable_id
    exact h
  · have h : Measurable fun x : ℝ => x := measurable_id
    exact h

omit [IsProbabilityMeasure P] in
lemma flip_admissible {X : Fin n → Ω → ℝ} (h : Admissible P X) (e : Fin n → Bool) :
    Admissible P (flip e X) where
  measurable i := (refl_measurable (e i)).comp (h.measurable i)
  independent := h.independent.comp (fun i => refl (e i)) fun i => refl_measurable (e i)
  mem i ω := by
    have := h.mem i ω
    unfold flip refl
    split_ifs
    · exact this
    · constructor <;> linarith [this.1, this.2]

omit [MeasurableSpace Ω] in
lemma total_flip (e : Fin n → Bool) (X : Fin n → Ω → ℝ) (ω : Ω) :
    total (flip e X) ω = flipSum e fun i => X i ω := rfl

lemma fac_reflect (k : ℤ) (i j : Fin n) (x : ℝ) :
    fac k i j (1 - x) =
      if j = i then -(starRingEnd ℂ) (fac k i j x) else (starRingEnd ℂ) (fac k i j x) := by
  unfold fac
  split_ifs
  · rw [ch_reflect, map_mul, Complex.conj_ofReal, ← neg_mul, ← Complex.ofReal_neg]
    congr 3; ring
  · exact ch_reflect k x

/-- If some factor vanishes, reflection does not increase the coefficient. -/
lemma coef_flip_le {X : Fin n → Ω → ℝ} (h : Admissible P X) (k : ℤ)
    (hz : ∫ ω, ch k (total X ω) ∂P = 0) :
    ‖∑ e : Fin n → Bool, ∫ ω, ((total (flip e X) ω - n / 2 : ℝ) : ℂ) * ch k (total (flip e X) ω) ∂P‖
      ≤ 2 ^ n * ‖∫ ω, ((total X ω - n / 2 : ℝ) : ℂ) * ch k (total X ω) ∂P‖ := by
  classical
  obtain ⟨a, -, ha⟩ := prod_eq_zero_iff.1 ((ch_total h k).symm.trans hz)
  set w : Fin n → Fin n → ℂ := fun i j => ∫ ω, fac k i j (X j ω) ∂P with hw
  have hwa : ∀ i, i ≠ a → w i a = 0 := by
    intro i hi
    simp only [hw, fac, ite_eq_right hi.symm]; exact ha
  have h1 : ∀ e : Fin n → Bool,
      ∫ ω, ((total (flip e X) ω - n / 2 : ℝ) : ℂ) * ch k (total (flip e X) ω) ∂P =
        ∑ i, ∏ j, ∫ ω, fac k i j (refl (e j) (X j ω)) ∂P := fun e => coef_total (flip_admissible h e) k
  have h2 : ∀ i j, ∑ b : Bool, ∫ ω, fac k i j (refl b (X j ω)) ∂P =
      w i j + if j = i then -(starRingEnd ℂ) (w i j) else (starRingEnd ℂ) (w i j) := by
    intro i j
    rw [Fintype.sum_bool]
    congr 1
    have : ∀ ω, fac k i j (refl false (X j ω)) =
      if j = i then -(starRingEnd ℂ) (fac k i j (X j ω)) else (starRingEnd ℂ) (fac k i j (X j ω)) :=
        fun ω => by simp only [refl]; exact fac_reflect k i j _
    simp only [this]
    split_ifs
    · rw [integral_neg, integral_conj]
    · rw [integral_conj]
  have h3 : ∑ e : Fin n → Bool, ∑ i, ∏ j, ∫ ω, fac k i j (refl (e j) (X j ω)) ∂P =
      ∑ i, ∏ j, (w i j + if j = i then -(starRingEnd ℂ) (w i j) else (starRingEnd ℂ) (w i j)) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [← h2]
    rw [prod_univ_sum, Fintype.piFinset_univ]
  simp only [h1]
  rw [h3, coef_total h k]
  rw [sum_eq_single a, sum_eq_single a]
  · rw [norm_prod, norm_prod]
    have h4 : (2 : ℝ) ^ n * ∏ j, ‖w a j‖ = ∏ j, (2 * ‖w a j‖) := by
      rw [prod_mul_distrib]; simp
    change _ ≤ (2 : ℝ) ^ n * ∏ j, ‖w a j‖
    rw [h4]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    refine (norm_add_le _ _).trans ?_
    split_ifs
    · rw [norm_neg, RCLike.norm_conj]; linarith
    · rw [RCLike.norm_conj]; linarith
  · intro i _ hi; exact prod_eq_zero (mem_univ a) (hwa i hi)
  · simp
  · intro i _ hi
    refine prod_eq_zero (mem_univ a) ?_
    rw [hwa i hi]; simp
  · simp

omit [IsProbabilityMeasure P] in
lemma ch_flip_eq_zero {X : Fin n → Ω → ℝ} (h : Admissible P X) (k : ℤ)
    (hz : ∫ ω, ch k (total X ω) ∂P = 0) :
    ∑ e : Fin n → Bool, ∫ ω, ch k (total (flip e X) ω) ∂P = 0 := by
  classical
  obtain ⟨a, -, ha⟩ := prod_eq_zero_iff.1 ((ch_total h k).symm.trans hz)
  have h1 : ∀ e : Fin n → Bool, ∫ ω, ch k (total (flip e X) ω) ∂P =
      ∏ j, ∫ ω, ch k (refl (e j) (X j ω)) ∂P := fun e => ch_total (flip_admissible h e) k
  simp only [h1]
  have h2 := prod_univ_sum (fun _ : Fin n => (univ : Finset Bool))
    fun j b => ∫ ω, ch k (refl b (X j ω)) ∂P
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  refine prod_eq_zero (mem_univ a) ?_
  rw [Fintype.sum_bool]
  simp only [refl, ite_true, Bool.false_eq_true, ite_false, ch_reflect]
  rw [integral_conj, ha]; simp

end ResidueVariance
