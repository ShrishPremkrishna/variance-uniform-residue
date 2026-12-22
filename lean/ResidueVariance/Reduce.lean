import ResidueVariance.Model

/-! # The variance inequality for a uniform residue -/

open Finset MeasureTheory ProbabilityTheory

namespace ResidueVariance

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

/-- Independent fair signs. -/
noncomputable def signs (n : ℕ) : Measure (Fin n → Bool) :=
  ((2 : ENNReal) ^ n)⁻¹ • Measure.count

instance : IsProbabilityMeasure (signs n) := ⟨by
  have : (Measure.count (Set.univ : Set (Fin n → Bool))) = 2 ^ n := by
    rw [Measure.count_apply MeasurableSet.univ, Set.encard_univ]
    simp [ENat.card_eq_coe_fintype_card]
  rw [signs, smul_apply, this, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (by finiteness)⟩

lemma integral_signs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : (Fin n → Bool) → E) : ∫ e, f e ∂signs n = ((2 : ℝ) ^ n)⁻¹ • ∑ e, f e := by
  rw [signs, integral_smul_measure, integral_fintype Integrable.of_finite]
  simp [Measure.real]

/-- The sum of the reflected variables. -/
noncomputable def starSum (X : Fin n → Ω → ℝ) (z : Ω × (Fin n → Bool)) : ℝ := total (flip z.2 X) z.1

omit [IsProbabilityMeasure P] in
lemma starSum_measurable {X : Fin n → Ω → ℝ} (h : Admissible P X) : Measurable (starSum X) :=
  measurable_from_prod_countable_left fun e => measurable_total (flip_admissible h e).measurable

omit [IsProbabilityMeasure P] in
lemma starSum_abs {X : Fin n → Ω → ℝ} (h : Admissible P X) (z : Ω × (Fin n → Bool)) :
    |starSum X z| ≤ n := by
  have := total_mem (flip_admissible h z.2).mem z.1
  rw [abs_le]; exact ⟨by
    have h1 : 0 ≤ starSum X z := this.1
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith, this.2⟩

/-- Averages over the signs of linear and quadratic expressions. -/
lemma flipSum_sub (e : Fin n → Bool) (x : Fin n → ℝ) :
    flipSum e x - n / 2 = ∑ i, 2 * (x i - 1 / 2) * sg (e i) := by
  have : ∀ i, refl (e i) (x i) = 1 / 2 + 2 * (x i - 1 / 2) * sg (e i) := by
    intro i; cases e i <;> simp [refl, sg] <;> ring
  simp only [flipSum, this, sum_add_distrib]
  simp; ring

lemma sum_flipSum (x : Fin n → ℝ) : ∑ e : Fin n → Bool, (flipSum e x - n / 2) = 0 := by
  refine sum_eq_zero_of_odd _ fun e => ?_
  simp only [flipSum_sub, sg_not, mul_neg, sum_neg_distrib]

lemma sum_flipSum_sq (x : Fin n → ℝ) :
    ∑ e : Fin n → Bool, (flipSum e x - n / 2) ^ 2 = 2 ^ n * ∑ i, (x i - 1 / 2) ^ 2 := by
  have h1 : ∀ e : Fin n → Bool, (flipSum e x - n / 2) ^ 2 =
      ∑ i, ∑ j, 4 * (x i - 1 / 2) * (x j - 1 / 2) * (sg (e i) * sg (e j)) := by
    intro e
    rw [flipSum_sub, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [h1]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_eq_single i]
  · rw [← mul_sum, sum_sg_sq]; ring
  · intro j _ hj
    rw [← mul_sum, sum_sg_mul_sg i j hj.symm, mul_zero]
  · simp

lemma variance_total {X : Fin n → Ω → ℝ} (h : Admissible P X) :
    Var[total X; P] = ∑ i, Var[X i; P] := by
  have h1 : total X = ∑ i, X i := by ext ω; simp [total]
  rw [h1]
  refine IndepFun.variance_sum (fun i _ => memLp_of_bdd _ (h.measurable i) 1 fun ω => ?_)
    fun i _ j _ hij => h.independent.indepFun hij
  have := h.mem i ω
  rw [abs_le]; exact ⟨by linarith [this.1], this.2⟩

lemma integrable_var {X : Fin n → Ω → ℝ} (h : Admissible P X) (i : Fin n) : Integrable (X i) P :=
  integrable_of_bdd (h.measurable i).aestronglyMeasurable 1 fun ω => by
    have := h.mem i ω
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [this.1], this.2⟩

lemma integral_sq_half {X : Fin n → Ω → ℝ} (h : Admissible P X) (i : Fin n) :
    ∫ ω, (X i ω - 1 / 2) ^ 2 ∂P = Var[X i; P] + (∫ ω, X i ω ∂P - 1 / 2) ^ 2 := by
  have hL : MemLp (X i) 2 P := memLp_of_bdd _ (h.measurable i) 1 fun ω => by
    have := h.mem i ω
    rw [abs_le]; exact ⟨by linarith [this.1], this.2⟩
  rw [variance_eq_sub hL]
  have e : ∀ ω, (X i ω - 1 / 2) ^ 2 = (X i ^ 2) ω - X i ω + 1 / 4 := fun ω => by
    simp only [Pi.pow_apply]; ring
  simp only [e]
  have hq : Integrable (fun ω => (X i ^ 2) ω) P := hL.integrable_sq
  have s1 : ∫ ω, ((X i ^ 2) ω - X i ω + 1 / 4) ∂P =
      ∫ ω, ((X i ^ 2) ω - X i ω) ∂P + ∫ _ω, (1 / 4 : ℝ) ∂P :=
    integral_add (hq.sub (integrable_var h i)) (integrable_const _)
  have s2 : ∫ ω, ((X i ^ 2) ω - X i ω) ∂P = ∫ ω, (X i ^ 2) ω ∂P - ∫ ω, X i ω ∂P :=
    integral_sub hq (integrable_var h i)
  rw [s1, s2]
  simp; ring

/-- The product space carrying the reflected variables. -/
noncomputable abbrev prodP (P : Measure Ω) (n : ℕ) : Measure (Ω × (Fin n → Bool)) := P.prod (signs n)

lemma integral_star_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : Ω × (Fin n → Bool) → E) (hF : Integrable F (prodP P n)) :
    ∫ z, F z ∂prodP P n = ((2 : ℝ) ^ n)⁻¹ • ∑ e, ∫ ω, F (ω, e) ∂P := by
  rw [integral_prod_symm F hF, integral_signs]

lemma integral_star_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : Ω × (Fin n → Bool) → E) (hF : Integrable F (prodP P n)) :
    ∫ z, F z ∂prodP P n = ∫ ω, ((2 : ℝ) ^ n)⁻¹ • ∑ e, F (ω, e) ∂P := by
  rw [integral_prod F hF]
  simp only [integral_signs]

lemma floor_measurable : Measurable fun s : ℝ => (⌊s⌋ : ℝ) :=
  (measurable_from_top (f := fun m : ℤ => (m : ℝ))).comp Int.measurable_floor

lemma ceil_measurable : Measurable fun s : ℝ => (⌈s⌉ : ℝ) :=
  (measurable_from_top (f := fun m : ℤ => (m : ℝ))).comp Int.measurable_ceil

lemma saw_measurable : Measurable saw :=
  measurable_id.sub ((floor_measurable.add ceil_measurable).div_const 2)

lemma offInt_measurable : Measurable offInt := ceil_measurable.sub floor_measurable

lemma saw_fract (s : ℝ) : saw (Int.fract s) = saw s := by
  unfold saw Int.fract
  rw [Int.floor_sub_intCast, Int.ceil_sub_intCast]; push_cast; ring

lemma offInt_fract (s : ℝ) : offInt (Int.fract s) = offInt s := by
  unfold offInt Int.fract
  rw [Int.floor_sub_intCast, Int.ceil_sub_intCast]; push_cast; ring

lemma offInt_eq {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    offInt x = 1 - Set.indicator {0} (fun _ => (1 : ℝ)) x := by
  have hf : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.2 hx
  rcases eq_or_lt_of_le hx.1 with h | h
  · subst h; simp [offInt]
  · have hc : ⌈x⌉ = 1 := by
      rw [Int.ceil_eq_iff]; exact ⟨by push_cast; linarith, by push_cast; exact hx.2.le⟩
    rw [Set.indicator_of_notMem (by simpa using h.ne')]
    simp [offInt, hf, hc]

lemma endDist_nonneg {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ endDist x :=
  le_min h.1 (sub_nonneg.2 h.2)

lemma endDist_measurable : Measurable endDist :=
  measurable_id.min (measurable_const.sub measurable_id)

lemma spread_integrable {X : Fin n → Ω → ℝ} (h : Admissible P X) :
    Integrable (fun ω => ∑ i, endDist (X i ω) - ⨆ i, endDist (X i ω)) P := by
  have hdm : ∀ i, Measurable fun ω => endDist (X i ω) := fun i =>
    endDist_measurable.comp (h.measurable i)
  have hdb : ∀ i ω, endDist (X i ω) ∈ Set.Icc (0 : ℝ) 1 := fun i ω =>
    ⟨endDist_nonneg (h.mem i ω), (min_le_left _ _).trans (h.mem i ω).2⟩
  have a : Integrable (fun ω => ∑ i, endDist (X i ω)) P :=
    integrable_finsetSum univ fun i _ => integrable_of_bdd (hdm i).aestronglyMeasurable 1 fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hdb i ω).1]; exact (hdb i ω).2
  have b : Integrable (fun ω => ⨆ i, endDist (X i ω)) P := by
    refine integrable_of_bdd (Measurable.iSup hdm).aestronglyMeasurable 1 fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.iSup_nonneg fun i => (hdb i ω).1)]
    exact Real.iSup_le (fun i => (hdb i ω).2) zero_le_one
  exact a.sub b

/-- **The variance inequality**, for every admissible value of the parameter `t`. -/
theorem main_bound {u : Measure ℝ} {K : Set ℤ} {G : Set ℝ} (hu : Model u K G)
    {X : Fin n → Ω → ℝ} (h : Admissible P X) (hR : P.map (residue X) = u)
    (hG : ∀ e ω, Int.fract (total (flip e X) ω) ∈ G) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    meanCondVar P X ≤ ((n : ℝ) - 1 + u.real {0}) / 4 - ∑ i, (∫ ω, X i ω ∂P - 1 / 2) ^ 2
      - (t * spread P X - t ^ 2 / 4) := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have := hu.prob
  have hSm := measurable_total h.measurable
  have hSb : ∀ ω, |total X ω| ≤ n := fun ω => by
    have := total_mem h.mem ω
    rw [abs_le]; exact ⟨by linarith [this.1, this.2], this.2⟩
  set T := starSum X with hT
  set Q := prodP P n with hQ
  have hTm : Measurable T := starSum_measurable h
  have hTb : ∀ z, |T z| ≤ n := starSum_abs h
  have hRT : Measurable fun z => Int.fract (T z) := measurable_fract.comp hTm
  have hcoef0 : ∀ k ∈ K, ∫ ω, ch k (total X ω) ∂P = 0 := by
    intro k hk
    have := hu.coef k hk
    have e : ∫ x, ch k x ∂P.map (residue X) = ∫ ω, ch k (residue X ω) ∂P :=
      integral_map (measurable_fract.comp hSm).aemeasurable (ch_measurable k).aestronglyMeasurable
    rw [← hR, e] at this
    simpa only [residue, ch_fract] using this
  -- the reflected residue is uniform
  have hmap : Q.map (fun z => Int.fract (T z)) = u := by
    refine hu.unique _ (probMap hRT) ?_ fun k hk => ?_
    · exact (ae_map_iff hRT.aemeasurable hu.meas).2 (Filter.Eventually.of_forall fun z => hG z.2 z.1)
    · rw [integral_map hRT.aemeasurable (ch_measurable k).aestronglyMeasurable]
      simp only [ch_fract]
      rw [integral_star_left (fun z => ch k (T z)) (integrable_of_bdd
        ((ch_measurable k).comp hTm).aestronglyMeasurable 1 fun z => (ch_norm k _).le)]
      have := ch_flip_eq_zero h k (hcoef0 k hk)
      simp only [hT, starSum]
      rw [this, smul_zero]
  -- the variance of the conditional mean does not increase
  have hW : Var[Q[T | sig fun z => Int.fract (T z)]; Q] ≤ Var[P[total X | sig (residue X)]; P] := by
    have s1 := hasSum_variance hu T hTm n (Nat.cast_nonneg n) hTb (n / 2) hmap
    have s2 := hasSum_variance (P := P) hu (total X) hSm n (Nat.cast_nonneg n) hSb (n / 2) hR
    refine hasSum_le (fun k => ?_) s1 s2
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have hi : Integrable (fun z => ((T z - n / 2 : ℝ) : ℂ) * ch k (T z)) Q := by
      refine integrable_of_bdd ((Complex.measurable_ofReal.comp (hTm.sub_const _)).mul
        ((ch_measurable k).comp hTm)).aestronglyMeasurable (n + |(n : ℝ) / 2|) fun z => ?_
      rw [norm_mul, ch_norm, mul_one, Complex.norm_real]
      exact (abs_sub_le' _ _).trans (add_le_add_left (hTb z) _)
    rw [integral_star_left (fun z => ((T z - n / 2 : ℝ) : ℂ) * ch k (T z)) hi, norm_smul, norm_inv, norm_pow, Real.norm_ofNat]
    rw [inv_mul_le_iff₀ hN]
    exact coef_flip_le h k (hcoef0 k k.2)
  -- total variance
  have hTL : MemLp T 2 Q := memLp_of_bdd T hTm n hTb
  have hSL : MemLp (total X) 2 P := memLp_of_bdd _ hSm n hSb
  have v1 : meanCondVar P X + Var[P[total X | sig (residue X)]; P] = Var[total X; P] :=
    integral_condVar_add_variance_condExp (measurable_fract.comp hSm).comap_le hSL
  have v2 : mcv Q T (fun z => Int.fract (T z)) + Var[Q[T | sig fun z => Int.fract (T z)]; Q] =
      Var[T; Q] := integral_condVar_add_variance_condExp hRT.comap_le hTL
  have hTi : Integrable T Q := hTL.integrable one_le_two
  have hmean : ∫ z, T z ∂Q = n / 2 := by
    have h1 : ∫ z, (T z - n / 2) ∂Q = 0 := by
      rw [integral_star_right (fun z => T z - n / 2) (hTi.sub (integrable_const _))]
      have : ∀ ω, ∑ e, (T (ω, e) - n / 2) = 0 := fun ω => sum_flipSum fun i => X i ω
      simp only [this, smul_zero, integral_zero]
    have h2 : ∫ z, (T z - n / 2) ∂Q = ∫ z, T z ∂Q - ∫ _z, (n / 2 : ℝ) ∂Q :=
      integral_sub hTi (integrable_const _)
    rw [h2] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    linarith
  have hvT : Var[T; Q] = Var[total X; P] + ∑ i, (∫ ω, X i ω ∂P - 1 / 2) ^ 2 := by
    rw [variance_eq_integral hTm.aemeasurable, hmean]
    have hi : Integrable (fun z => (T z - n / 2) ^ 2) Q := (hTL.sub (memLp_const _)).integrable_sq
    rw [integral_star_right (fun z => (T z - n / 2) ^ 2) hi]
    have h2 : ∀ ω, ((2 : ℝ) ^ n)⁻¹ • ∑ e, (T (ω, e) - n / 2) ^ 2 = ∑ i, (X i ω - 1 / 2) ^ 2 := by
      intro ω
      have := sum_flipSum_sq fun i => X i ω
      change ((2 : ℝ) ^ n)⁻¹ • ∑ e : Fin n → Bool, (flipSum e (fun i => X i ω) - n / 2) ^ 2 = _
      rw [this, smul_eq_mul, inv_mul_cancel_left₀ hN.ne']
    simp only [h2]
    rw [integral_finsetSum _ fun i _ => ?_, variance_total h, ← sum_add_distrib]
    · exact sum_congr rfl fun i _ => integral_sq_half h i
    · refine integrable_of_bdd (((h.measurable i).sub_const _).pow_const 2).aestronglyMeasurable
        1 fun ω => ?_
      have := h.mem i ω
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [this.1, this.2]
  -- the prediction
  have hψm : Measurable fun x => (n : ℝ) / 2 + (1 - t) * saw x :=
    measurable_const.add (saw_measurable.const_mul _)
  have hsawb : ∀ x, |saw x| ≤ 1 := fun x => by
    have := saw_sq_le x
    rw [abs_le]; constructor <;> nlinarith
  have hψb : ∀ x, |(n : ℝ) / 2 + (1 - t) * saw x| ≤ n / 2 + 1 := fun x => by
    have h1 := abs_le.1 (hsawb x)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2]
  have p1 := mcv_le (P := Q) T (fun z => Int.fract (T z)) hTm hRT n (Nat.cast_nonneg n) hTb _ hψm _ hψb
  have p2 : ∫ z, (T z - (n / 2 + (1 - t) * saw (Int.fract (T z)))) ^ 2 ∂Q ≤
      (n : ℝ) / 4 - (∫ z, offInt (T z) ∂Q) / 4 - t * spread P X + t ^ 2 / 4 := by
    have hoffb : ∀ x, ‖offInt x‖ ≤ 1 := fun x => by
      rcases offInt_cases x with h | h <;> rw [h] <;> simp
    have hoi : Integrable (fun z => offInt (T z)) Q :=
      integrable_of_bdd (offInt_measurable.comp hTm).aestronglyMeasurable 1 fun z => hoffb _
    have hoi' : Integrable (fun ω => ((2 : ℝ) ^ n)⁻¹ • ∑ e, offInt (T (ω, e))) P := by
      have a : Integrable (fun ω => ∑ e, offInt (T (ω, e))) P := by
        refine integrable_finsetSum univ fun e _ => ?_
        exact integrable_of_bdd (offInt_measurable.comp
        (hTm.comp measurable_prodMk_right)).aestronglyMeasurable 1 fun ω => hoffb _
      exact a.smul ((2 : ℝ) ^ n)⁻¹
    have hsi := spread_integrable h
    have hli : Integrable (fun z => (T z - (n / 2 + (1 - t) * saw (Int.fract (T z)))) ^ 2) Q := by
      refine integrable_of_bdd ((hTm.sub (hψm.comp hRT)).pow_const 2).aestronglyMeasurable
        ((n + (n / 2 + 1)) ^ 2) fun z => ?_
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub_le' _ _).trans (add_le_add (hTb z) (hψb _))) 2
    rw [integral_star_right (fun z => (T z - (n / 2 + (1 - t) * saw (Int.fract (T z)))) ^ 2) hli,
      integral_star_right (fun z => offInt (T z)) hoi]
    have hrhs : (n : ℝ) / 4 - (∫ ω, ((2 : ℝ) ^ n)⁻¹ • ∑ e, offInt (T (ω, e)) ∂P) / 4 - t * spread P X
        + t ^ 2 / 4 = ∫ ω, ((n : ℝ) / 4 - (((2 : ℝ) ^ n)⁻¹ • ∑ e, offInt (T (ω, e))) / 4
          - t * (∑ i, endDist (X i ω) - ⨆ i, endDist (X i ω)) + t ^ 2 / 4) ∂P := by
      set A : Ω → ℝ := fun ω => ((2 : ℝ) ^ n)⁻¹ • ∑ e, offInt (T (ω, e))
      set B : Ω → ℝ := fun ω => ∑ i, endDist (X i ω) - ⨆ i, endDist (X i ω)
      have i1 : Integrable (fun ω => (n : ℝ) / 4 - A ω / 4) P := (integrable_const _).sub (hoi'.div_const 4)
      have i2 : Integrable (fun ω => t * B ω) P := hsi.const_mul t
      have s1 : ∫ ω, ((n : ℝ) / 4 - A ω / 4 - t * B ω + t ^ 2 / 4) ∂P =
          ∫ ω, ((n : ℝ) / 4 - A ω / 4 - t * B ω) ∂P + ∫ _ω, t ^ 2 / 4 ∂P :=
        integral_add (i1.sub i2) (integrable_const _)
      have s2 : ∫ ω, ((n : ℝ) / 4 - A ω / 4 - t * B ω) ∂P =
          ∫ ω, ((n : ℝ) / 4 - A ω / 4) ∂P - ∫ ω, t * B ω ∂P := integral_sub i1 i2
      have s3 : ∫ ω, ((n : ℝ) / 4 - A ω / 4) ∂P = ∫ _ω, (n : ℝ) / 4 ∂P - ∫ ω, A ω / 4 ∂P :=
        integral_sub (integrable_const _) (hoi'.div_const 4)
      have s4 : ∫ ω, A ω / 4 ∂P = (∫ ω, A ω ∂P) / 4 := integral_div _ _
      rw [s1, s2, s3, s4, integral_const_mul]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      rfl
    rw [hrhs]
    refine integral_mono_ae ?_ ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · have a := integrable_finsetSum (μ := P) univ (f := fun (e : Fin n → Bool) ω =>
          (T (ω, e) - (n / 2 + (1 - t) * saw (Int.fract (T (ω, e))))) ^ 2) fun e _ => integrable_of_bdd (((hTm.sub (hψm.comp hRT)).pow_const
        2).comp measurable_prodMk_right).aestronglyMeasurable ((n + (n / 2 + 1)) ^ 2) fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub_le' _ _).trans (add_le_add (hTb _) (hψb _))) 2
      exact a.smul ((2 : ℝ) ^ n)⁻¹
    · exact ((((integrable_const _).sub (hoi'.div_const 4)).sub (hsi.const_mul t)).add
        (integrable_const _))
    · have key := rounding_point (fun i => X i ω) (fun i => h.mem i ω) t ht0 ht1
      have e1 : ∀ e : Fin n → Bool, (T (ω, e) - (n / 2 + (1 - t) * saw (Int.fract (T (ω, e))))) ^ 2 =
          (flipSum e (fun i => X i ω) - n / 2 - (1 - t) * saw (flipSum e fun i => X i ω)) ^ 2 := by
        intro e
        rw [saw_fract]
        change (flipSum e (fun i => X i ω) - _) ^ 2 = _
        rw [sub_add_eq_sub_sub]; rfl
      simp only [e1, smul_eq_mul]
      change _ ≤ (n : ℝ) / 4 - (((2 : ℝ) ^ n)⁻¹ * ∑ e, offInt (flipSum e fun i => X i ω)) / 4 - _ + _
      rw [inv_mul_le_iff₀ hN]
      refine key.trans (le_of_eq ?_)
      field_simp
  have p3 : ∫ z, offInt (T z) ∂Q = 1 - u.real {0} := by
    have e1 : ∫ z, offInt (T z) ∂Q = ∫ x, offInt x ∂u := by
      rw [← hmap, integral_map hRT.aemeasurable offInt_measurable.aestronglyMeasurable]
      simp only [offInt_fract]
    have e2 : ∫ x, offInt x ∂u = ∫ x, (1 - Set.indicator {0} (fun _ => (1 : ℝ)) x) ∂u :=
      integral_congr_ae (by filter_upwards [hu.supp] with x hx; exact offInt_eq (hu.subset hx))
    have e3 : ∫ x, (1 - Set.indicator {0} (fun _ => (1 : ℝ)) x) ∂u =
        ∫ _x, (1 : ℝ) ∂u - ∫ x, Set.indicator {0} (fun _ => (1 : ℝ)) x ∂u :=
      integral_sub (integrable_const _) ((integrable_const _).indicator (measurableSet_singleton 0))
    rw [e1, e2, e3, integral_indicator_const _ (measurableSet_singleton 0)]
    simp
  rw [p3] at p2
  linarith

end ResidueVariance
