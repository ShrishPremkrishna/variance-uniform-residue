import ResidueVariance.Reduce

/-! # The deficit and the case of equality -/

open Finset MeasureTheory ProbabilityTheory

namespace ResidueVariance

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

/-- The second largest of the distances is a lower bound for their truncated sum. -/
lemma min_le_spread (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) {i j : Fin n} (hij : i ≠ j) :
    min (d i) (d j) ≤ ∑ k, d k - ⨆ k, d k := by
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_max d
  have hsup : (⨆ k, d k) = d m := le_antisymm (ciSup_le hm) (le_ciSup (Set.finite_range d).bddAbove m)
  rw [hsup, ← add_sum_erase univ d (mem_univ m), add_sub_cancel_left]
  by_cases h : m = i
  · have : j ∈ univ.erase m := mem_erase.2 ⟨by rw [h]; exact hij.symm, mem_univ _⟩
    exact (min_le_right _ _).trans (single_le_sum (fun k _ => hd k) this)
  · have : i ∈ univ.erase m := mem_erase.2 ⟨Ne.symm h, mem_univ _⟩
    exact (min_le_left _ _).trans (single_le_sum (fun k _ => hd k) this)

lemma spread_nonneg_pt (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) : 0 ≤ ∑ k, d k - ⨆ k, d k := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · simp
  · rw [sub_nonneg]
    exact ciSup_le fun i => single_le_sum (fun k _ => hd k) (mem_univ i)

omit [IsProbabilityMeasure P] in
lemma spread_nonneg {X : Fin n → Ω → ℝ} (h : Admissible P X) : 0 ≤ spread P X :=
  integral_nonneg fun ω => spread_nonneg_pt _ fun i => endDist_nonneg (h.mem i ω)

/-- Choosing the best `t` gives `Ψ`. -/
lemma Psi_attained (D : ℝ) (hD : 0 ≤ D) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 / 2 ∧ t * D - t ^ 2 / 4 = Psi D := by
  unfold Psi
  split_ifs with h
  · exact ⟨2 * D, by linarith, by linarith, by ring⟩
  · exact ⟨1 / 2, by norm_num, le_rfl, by ring⟩

lemma Psi_nonneg (D : ℝ) : 0 ≤ Psi D := by
  unfold Psi
  split_ifs with h
  · positivity
  · push Not at h; linarith

lemma Psi_eq_zero {D : ℝ} (h : Psi D ≤ 0) : D = 0 := by
  unfold Psi at h
  split_ifs at h with h1
  · exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h (sq_nonneg D))
  · push Not at h1; linarith

/-- A variable at the endpoints with mean `1/2` is a fair bit. -/
lemma fairBit_of {Y : Ω → ℝ} (hY : Measurable Y) (h0 : ∀ᵐ ω ∂P, endDist (Y ω) = 0)
    (hm : ∫ ω, Y ω ∂P = 1 / 2) : FairBit P Y := by
  have hA : MeasurableSet {ω | Y ω = 1} := hY (measurableSet_singleton 1)
  have hB : MeasurableSet {ω | Y ω = 0} := hY (measurableSet_singleton 0)
  have h01 : ∀ᵐ ω ∂P, Y ω = 0 ∨ Y ω = 1 := by
    filter_upwards [h0] with ω hω
    unfold endDist at hω
    rcases min_choice (Y ω) (1 - Y ω) with h | h <;> rw [h] at hω
    · exact Or.inl hω
    · right; linarith
  have h1 : P.real {ω | Y ω = 1} = 1 / 2 := by
    rw [← hm, ← integral_indicator_one hA]
    refine integral_congr_ae ?_
    filter_upwards [h01] with ω hω
    rcases hω with h | h <;> simp [Set.indicator, h]
  refine ⟨?_, h1⟩
  have h2 : ∫ ω, (1 - Y ω) ∂P = P.real {ω | Y ω = 0} := by
    rw [← integral_indicator_one hB]
    refine integral_congr_ae ?_
    filter_upwards [h01] with ω hω
    rcases hω with h | h <;> simp [Set.indicator, h]
  have hi : Integrable Y P := by
    by_contra hc
    rw [integral_undef hc] at hm; norm_num at hm
  rw [← h2, integral_sub (integrable_const _) hi, hm]; simp; norm_num

lemma ae_01_of_fairBit {Y : Ω → ℝ} (hY : Measurable Y) (h : FairBit P Y) :
    ∀ᵐ ω ∂P, Y ω = 0 ∨ Y ω = 1 := by
  have hA : MeasurableSet {ω | Y ω = 0} := hY (measurableSet_singleton 0)
  have hB : MeasurableSet {ω | Y ω = 1} := hY (measurableSet_singleton 1)
  have hd : Disjoint {ω | Y ω = 0} {ω | Y ω = 1} := by
    rw [Set.disjoint_left]; intro ω h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2; rw [h1] at h2; norm_num at h2
  have hu : P.real ({ω | Y ω = 0} ∪ {ω | Y ω = 1}) = 1 := by
    rw [measureReal_union hd hB, h.1, h.2]; norm_num
  have h2 := (prob_compl_eq_zero_iff (μ := P) (hA.union hB)).2 (by
    rw [Measure.real, ENNReal.toReal_eq_one_iff] at hu; exact hu)
  exact h2

/-- In the case of equality all variables but one are fair bits. -/
theorem equality_forward {X : Fin n → Ω → ℝ} (h : Admissible P X) (hn : 0 < n)
    (hb : ∑ i, (∫ ω, X i ω ∂P - 1 / 2) ^ 2 + Psi (spread P X) ≤ 0) :
    ∃ a, (∀ i ≠ a, FairBit P (X i)) ∧ ∫ ω, X a ω ∂P = 1 / 2 := by
  have hs0 : 0 ≤ ∑ i, (∫ ω, X i ω ∂P - 1 / 2) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hP0 := Psi_nonneg (spread P X)
  have hmean : ∀ i, ∫ ω, X i ω ∂P = 1 / 2 := by
    intro i
    have h1 : ∑ i, (∫ ω, X i ω ∂P - 1 / 2) ^ 2 = 0 := by linarith
    have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h1 i (mem_univ i)
    have h3 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
    linarith
  have hD : spread P X = 0 := Psi_eq_zero (by linarith)
  have hae : ∀ᵐ ω ∂P, ∑ i, endDist (X i ω) - ⨆ i, endDist (X i ω) = 0 := by
    have := (integral_eq_zero_iff_of_nonneg (fun ω => spread_nonneg_pt _ fun i =>
      endDist_nonneg (h.mem i ω)) (spread_integrable h)).1 hD
    exact this
  have key : ∃ a, ∀ i ≠ a, ∀ᵐ ω ∂P, endDist (X i ω) = 0 := by
    by_cases hall : ∀ i, ∀ᵐ ω ∂P, endDist (X i ω) = 0
    · exact ⟨⟨0, hn⟩, fun i _ => hall i⟩
    · rw [not_forall] at hall
      obtain ⟨a, ha⟩ := hall
      refine ⟨a, fun i hi => ?_⟩
      have hset : MeasurableSet {x : ℝ | endDist x = 0}ᶜ :=
        (endDist_measurable (measurableSet_singleton 0)).compl
      have hind : IndepFun (X i) (X a) P := h.independent.indepFun hi
      have hprod := hind.measure_inter_preimage_eq_mul _ _ hset hset
      have hzero : P (X i ⁻¹' {x : ℝ | endDist x = 0}ᶜ ∩ X a ⁻¹' {x : ℝ | endDist x = 0}ᶜ) = 0 := by
        refine measure_mono_null (fun ω hω => ?_) hae
        have h1 : 0 < endDist (X i ω) := lt_of_le_of_ne (endDist_nonneg (h.mem i ω)) (Ne.symm hω.1)
        have h2 : 0 < endDist (X a ω) := lt_of_le_of_ne (endDist_nonneg (h.mem a ω)) (Ne.symm hω.2)
        have h3 := min_le_spread (fun k => endDist (X k ω)) (fun k => endDist_nonneg (h.mem k ω)) hi
        exact ne_of_gt (lt_of_lt_of_le (lt_min h1 h2) h3)
      rw [hzero] at hprod
      rcases mul_eq_zero.1 hprod.symm with h1 | h1
      · exact h1
      · exact absurd (ae_iff.2 h1) ha
  obtain ⟨a, ha⟩ := key
  exact ⟨a, fun i hi => fairBit_of (h.measurable i) (ha i hi) (hmean i), hmean a⟩

omit [IsProbabilityMeasure P] in
/-- If all variables but `X a` are bits, the residue is the fractional part of `X a`. -/
lemma residue_ae {X : Fin n → Ω → ℝ} (a : Fin n)
    (h01 : ∀ i ≠ a, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) :
    ∀ᵐ ω ∂P, residue X ω = Int.fract (X a ω) := by
  have hall : ∀ᵐ ω ∂P, ∀ i, i ≠ a → X i ω = 0 ∨ X i ω = 1 :=
    ae_all_iff.2 fun i => by
      by_cases hi : i = a
      · exact Filter.Eventually.of_forall fun ω h => absurd hi h
      · filter_upwards [h01 i hi] with ω hω _ using hω
  filter_upwards [hall] with ω hω
  have : ∃ m : ℤ, ∑ i ∈ univ.erase a, X i ω = m := by
    refine ⟨∑ i ∈ univ.erase a, if X i ω = 1 then 1 else 0, ?_⟩
    push_cast
    refine sum_congr rfl fun i hi => ?_
    rcases hω i (ne_of_mem_erase hi) with h | h <;> simp [h]
  obtain ⟨m, hm⟩ := this
  unfold residue total
  rw [← add_sum_erase univ (fun i => X i ω) (mem_univ a), hm, Int.fract_add_intCast]

/-- The deviation of `X a` from its prediction by the fractional part. -/
noncomputable def dev (x : ℝ) : ℝ := x - Int.fract x - if Int.fract x = 0 then 1 / 2 else 0

lemma fract_eq_zero_set : MeasurableSet {x : ℝ | Int.fract x = 0} :=
  measurable_fract (measurableSet_singleton 0)

lemma dev_measurable : Measurable dev :=
  (measurable_id.sub measurable_fract).sub
    (Measurable.ite fract_eq_zero_set measurable_const measurable_const)

lemma dev_cases {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (Int.fract x = 0 ∧ dev x ^ 2 = 1 / 4 ∧ |dev x| ≤ 1 / 2) ∨ (Int.fract x ≠ 0 ∧ dev x = 0) := by
  rcases eq_or_lt_of_le hx.2 with h | h
  · subst h; left; norm_num [dev]
  · have hf : Int.fract x = x := Int.fract_eq_self.2 ⟨hx.1, h⟩
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · subst h0; left; norm_num [dev, abs_of_nonneg]
    · right; rw [hf]; exact ⟨h0.ne', by simp [dev, hf, h0.ne']⟩

/-- The centred independent pieces of `S` when all variables but `X a` are fair bits. -/
noncomputable def piece (a i : Fin n) (x : ℝ) : ℝ := if i = a then dev x else x - 1 / 2

lemma piece_measurable (a i : Fin n) : Measurable (piece a i) := by
  unfold piece
  split_ifs
  · exact dev_measurable
  · exact measurable_id.sub_const _

lemma piece_abs_le (a i : Fin n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : |piece a i x| ≤ 1 := by
  unfold piece
  split_ifs with hi
  · rcases dev_cases hx with h1 | h1
    · exact h1.2.2.trans (by norm_num)
    · rw [h1.2]; norm_num
  · rw [abs_le]; constructor <;> linarith [hx.1, hx.2]

/-- The sum of the pieces has the right second moment and is orthogonal to functions of the
residue. -/
theorem pieces {u : Measure ℝ} [IsProbabilityMeasure u] {X : Fin n → Ω → ℝ}
    (h : Admissible P X) (humean : ∫ x, x ∂u = (1 - u.real {0}) / 2) (a : Fin n)
    (hf : ∀ i ≠ a, FairBit P (X i)) (hm : ∫ ω, X a ω ∂P = 1 / 2)
    (hu : P.map (fun ω => Int.fract (X a ω)) = u) :
    ∫ ω, (∑ i, piece a i (X i ω)) ^ 2 ∂P = ((n : ℝ) - 1 + u.real {0}) / 4 ∧
      ∀ ψ : ℝ → ℝ, Measurable ψ → (∃ C, ∀ x, |ψ x| ≤ C) →
        ∫ ω, (∑ i, piece a i (X i ω)) * ψ (Int.fract (X a ω)) ∂P = 0 := by
  classical
  have hfm : Measurable fun ω => Int.fract (X a ω) := measurable_fract.comp (h.measurable a)
  have h01 : ∀ i ≠ a, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1 := fun i hi =>
    ae_01_of_fairBit (h.measurable i) (hf i hi)
  have hres := residue_ae a h01
  have hρ : P.real {ω | Int.fract (X a ω) = 0} = u.real {0} := by
    rw [← hu, map_measureReal_apply hfm (measurableSet_singleton 0)]; rfl
  have hfmean : ∫ ω, Int.fract (X a ω) ∂P = (1 - u.real {0}) / 2 := by
    have e : ∫ x, x ∂P.map (fun ω => Int.fract (X a ω)) = ∫ ω, Int.fract (X a ω) ∂P :=
      integral_map hfm.aemeasurable measurable_id.aestronglyMeasurable
    rw [← humean, ← hu, e]
  have hXi : ∀ i, Integrable (X i) P := integrable_var h
  have hfi : Integrable (fun ω => Int.fract (X a ω)) P :=
    integrable_of_bdd hfm.aestronglyMeasurable 1 fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
  have hAm : MeasurableSet {ω | Int.fract (X a ω) = 0} := hfm (measurableSet_singleton 0)
  have hite : ∀ c : ℝ, ∫ ω, (if Int.fract (X a ω) = 0 then c else 0) ∂P = u.real {0} * c := by
    intro c
    have e : ∀ ω, (if Int.fract (X a ω) = 0 then c else 0) =
        Set.indicator {ω | Int.fract (X a ω) = 0} (fun _ => c) ω := fun ω => by
      simp [Set.indicator]
    simp only [e]
    rw [integral_indicator_const _ hAm, hρ, smul_eq_mul]
  have hitei : ∀ c : ℝ, Integrable (fun ω => if Int.fract (X a ω) = 0 then c else 0) P := by
    intro c
    exact integrable_of_bdd (Measurable.ite hAm measurable_const
      measurable_const).aestronglyMeasurable |c| fun ω => by
        split_ifs <;> simp
  -- the centred independent pieces
  let F : Fin n → ℝ → ℝ := piece a
  have hFm : ∀ i, Measurable (F i) := piece_measurable a
  let Y : Fin n → Ω → ℝ := fun i ω => F i (X i ω)
  have hYm : ∀ i, Measurable (Y i) := fun i => (hFm i).comp (h.measurable i)
  have hYind : iIndepFun Y P := h.independent.comp F hFm
  have hYb : ∀ i ω, |Y i ω| ≤ 1 := fun i ω => piece_abs_le a i (h.mem i ω)
  have hYi : ∀ i, Integrable (Y i) P := fun i =>
    integrable_of_bdd (hYm i).aestronglyMeasurable 1 (hYb i)
  have hEi : ∀ i ≠ a, ∫ ω, X i ω ∂P = 1 / 2 := by
    intro i hi
    have hB : MeasurableSet {ω | X i ω = 1} := h.measurable i (measurableSet_singleton 1)
    rw [← (hf i hi).2, ← integral_indicator_one hB]
    refine integral_congr_ae ?_
    filter_upwards [h01 i hi] with ω hω
    rcases hω with h | h <;> simp [Set.indicator, h]
  have hY0 : ∀ i, ∫ ω, Y i ω ∂P = 0 := by
    intro i
    by_cases hi : i = a
    · subst hi
      have e : ∀ ω, Y i ω = X i ω - Int.fract (X i ω) - if Int.fract (X i ω) = 0 then 1 / 2 else 0 :=
        fun ω => by simp only [Y, F, piece, ite_true, dev]
      simp only [e]
      have s1 : ∫ ω, (X i ω - Int.fract (X i ω) - if Int.fract (X i ω) = 0 then 1 / 2 else 0) ∂P =
          ∫ ω, (X i ω - Int.fract (X i ω)) ∂P - ∫ ω, (if Int.fract (X i ω) = 0 then 1 / 2 else 0) ∂P :=
        integral_sub ((hXi i).sub hfi) (hitei _)
      rw [s1, integral_sub (hXi i) hfi, hm, hfmean, hite]
      ring
    · have e : ∀ ω, Y i ω = X i ω - 1 / 2 := fun ω => by simp only [Y, F, piece, ite_eq_right hi]
      simp only [e]
      rw [integral_sub (hXi i) (integrable_const _), hEi i hi]; simp
  have hYsq : ∀ i, ∫ ω, Y i ω ^ 2 ∂P = if i = a then u.real {0} / 4 else 1 / 4 := by
    intro i
    by_cases hi : i = a
    · subst hi
      rw [ite_eq_left rfl]
      have e : ∀ ω, Y i ω ^ 2 = if Int.fract (X i ω) = 0 then 1 / 4 else 0 := fun ω => by
        simp only [Y, F, piece, ite_true]
        rcases dev_cases (h.mem i ω) with h1 | h1
        · rw [ite_eq_left h1.1, h1.2.1]
        · rw [ite_eq_right h1.1, h1.2]; norm_num
      simp only [e]
      rw [hite]; ring
    · rw [ite_eq_right hi]
      have : ∫ ω, Y i ω ^ 2 ∂P = ∫ _ω, (1 / 4 : ℝ) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [h01 i hi] with ω hω
        simp only [Y, F, piece, ite_eq_right hi]
        rcases hω with h | h <;> rw [h] <;> norm_num
      rw [this]; simp
  have hYL : ∀ i, MemLp (Y i) 2 P := fun i => memLp_of_bdd _ (hYm i) 1 (hYb i)
  set T : Ω → ℝ := fun ω => ∑ i, Y i ω with hT
  have hTm : Measurable T := Finset.measurable_fun_sum _ fun i _ => hYm i
  have hTb : ∀ ω, |T ω| ≤ n := fun ω => (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun i _ => hYb i ω).trans (by simp))
  have hTsq : ∫ ω, T ω ^ 2 ∂P = ((n : ℝ) - 1 + u.real {0}) / 4 := by
    have hT0 : ∫ ω, T ω ∂P = 0 := by
      rw [hT, integral_finsetSum _ fun i _ => hYi i]; exact sum_eq_zero fun i _ => hY0 i
    have hv : Var[T; P] = ∑ i, Var[Y i; P] := by
      have h1 : T = ∑ i, Y i := by ext ω; simp [hT]
      rw [h1]
      exact IndepFun.variance_sum (fun i _ => hYL i) fun i _ j _ hij => hYind.indepFun hij
    have h1 : ∫ ω, T ω ^ 2 ∂P = Var[T; P] := by
      rw [variance_eq_integral hTm.aemeasurable, hT0]; simp
    have h2 : ∀ i, Var[Y i; P] = if i = a then u.real {0} / 4 else 1 / 4 := fun i => by
      rw [variance_eq_integral (hYm i).aemeasurable, hY0 i, ← hYsq i]; simp
    rw [h1, hv]
    simp only [h2]
    rw [← add_sum_erase univ _ (mem_univ a), ite_eq_left rfl,
      sum_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi), sum_const, card_erase_of_mem (mem_univ a)]
    have hn : 0 < n := a.pos
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn]
    push_cast; ring
  -- orthogonality to functions of the residue
  have horth : ∀ ψ : ℝ → ℝ, Measurable ψ → (∃ C, ∀ x, |ψ x| ≤ C) →
      ∫ ω, T ω * ψ (Int.fract (X a ω)) ∂P = 0 := by
    rintro ψ hψ ⟨C, hC⟩
    have hψm : Measurable fun x : ℝ => ψ (Int.fract x) := hψ.comp measurable_fract
    have hi : ∀ i, Integrable (fun ω => Y i ω * ψ (Int.fract (X a ω))) P := fun i =>
      (hYi i).mul_bdd (c := C) (hψm.comp (h.measurable a)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => hC _)
    simp only [hT, sum_mul]
    rw [integral_finsetSum _ fun i _ => hi i]
    refine sum_eq_zero fun i _ => ?_
    by_cases hia : i = a
    · subst hia
      have e : ∀ ω, Y i ω * ψ (Int.fract (X i ω)) = Y i ω * ψ 0 := fun ω => by
        simp only [Y, F, piece, ite_true]
        rcases dev_cases (h.mem i ω) with h1 | h1
        · rw [h1.1]
        · rw [h1.2, zero_mul, zero_mul]
      simp only [e]
      rw [integral_mul_const, hY0, zero_mul]
    · have hind : IndepFun (Y i) (fun ω => ψ (Int.fract (X a ω))) P :=
        (h.independent.indepFun hia).comp (hFm i) hψm
      rw [hind.integral_fun_mul_eq_mul_integral (hYm i).aestronglyMeasurable
        (hψm.comp (h.measurable a)).aestronglyMeasurable, hY0, zero_mul]
  exact ⟨hTsq, horth⟩

/-- **Equality is attained.** -/
theorem equality_backward {u : Measure ℝ} [IsProbabilityMeasure u] {X : Fin n → Ω → ℝ}
    (h : Admissible P X) (humean : ∫ x, x ∂u = (1 - u.real {0}) / 2) (a : Fin n)
    (hf : ∀ i ≠ a, FairBit P (X i)) (hm : ∫ ω, X a ω ∂P = 1 / 2)
    (hu : P.map (fun ω => Int.fract (X a ω)) = u) :
    ((n : ℝ) - 1 + u.real {0}) / 4 ≤ meanCondVar P X := by
  classical
  have hfm : Measurable fun ω => Int.fract (X a ω) := measurable_fract.comp (h.measurable a)
  have hres := residue_ae a fun i hi => ae_01_of_fairBit (h.measurable i) (hf i hi)
  obtain ⟨hTsq, horth⟩ := pieces h humean a hf hm hu
  set T : Ω → ℝ := fun ω => ∑ i, piece a i (X i ω) with hT
  have hpm := piece_measurable a
  have hpb : ∀ i ω, |piece a i (X i ω)| ≤ 1 := fun i ω => piece_abs_le a i (h.mem i ω)
  have hTm : Measurable T := Finset.measurable_fun_sum _ fun i _ => (hpm i).comp (h.measurable i)
  have hTb : ∀ ω, |T ω| ≤ n := fun ω => (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun i _ => hpb i ω).trans (by simp))
  -- comparison with the conditional mean
  have hSm := measurable_total h.measurable
  have hRm : Measurable (residue X) := measurable_fract.comp hSm
  have hSb : ∀ ω, |total X ω| ≤ n := fun ω => by
    have := total_mem h.mem ω
    rw [abs_le]; exact ⟨by linarith [this.1, this.2], this.2⟩
  obtain ⟨g, hg, hgB, hgV⟩ := mcv_eq (P := P) (total X) (residue X) hRm n (Nat.cast_nonneg n) hSb
  let k : ℝ → ℝ := fun x => max (-2) (min 2 x) + (if x = 0 then 1 / 2 else 0) + ((n : ℝ) - 1) / 2 - g x
  have hkm : Measurable k := by
    refine ((((measurable_const.max (measurable_const.min measurable_id)).add ?_).add_const _).sub hg)
    exact Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have hkb : ∀ x, |k x| ≤ 3 + n + n := by
    intro x
    have h1 := abs_le.1 (hgB x)
    have h2 : -2 ≤ max (-2) (min 2 x) := le_max_left _ _
    have h3 : max (-2) (min 2 x) ≤ 2 := max_le (by norm_num) (min_le_left _ _)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [k]
    rw [abs_le]
    split_ifs <;> constructor <;> linarith [h1.1, h1.2]
  have hdecomp : ∀ᵐ ω ∂P, total X ω - g (residue X ω) = T ω + k (Int.fract (X a ω)) := by
    filter_upwards [hres] with ω hω
    rw [hω]
    have hx0 := Int.fract_nonneg (X a ω)
    have hx1 := Int.fract_lt_one (X a ω)
    have hclamp : max (-2) (min 2 (Int.fract (X a ω))) = Int.fract (X a ω) := by
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    simp only [k, hclamp]
    have hTe : T ω = dev (X a ω) + ∑ i ∈ univ.erase a, (X i ω - 1 / 2) := by
      simp only [hT]
      rw [← add_sum_erase univ _ (mem_univ a)]
      congr 1
      · simp only [piece, ite_true]
      · exact sum_congr rfl fun i hi => by simp only [piece, ite_eq_right (ne_of_mem_erase hi)]
    have hSe : total X ω = X a ω + ∑ i ∈ univ.erase a, X i ω :=
      (add_sum_erase univ (fun i => X i ω) (mem_univ a)).symm
    rw [hTe, hSe, sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ a), card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub a.pos]
    unfold dev
    push_cast; ring
  have hV : meanCondVar P X = ∫ ω, (T ω + k (Int.fract (X a ω))) ^ 2 ∂P := by
    change mcv P (total X) (residue X) = _
    rw [hgV]
    exact integral_congr_ae (by filter_upwards [hdecomp] with ω hω; rw [hω])
  have hkfm : Measurable fun ω => k (Int.fract (X a ω)) := hkm.comp hfm
  have hTi : Integrable T P := integrable_of_bdd hTm.aestronglyMeasurable n hTb
  have i1 : Integrable (fun ω => T ω ^ 2) P := (memLp_of_bdd T hTm n hTb).integrable_sq
  have i2 : Integrable (fun ω => T ω * k (Int.fract (X a ω))) P :=
    hTi.mul_bdd (c := 3 + n + n) hkfm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => hkb _)
  have i3 : Integrable (fun ω => k (Int.fract (X a ω)) ^ 2) P :=
    (memLp_of_bdd _ hkfm _ fun ω => hkb _).integrable_sq
  have hexp : ∫ ω, (T ω + k (Int.fract (X a ω))) ^ 2 ∂P = ∫ ω, T ω ^ 2 ∂P +
      2 * ∫ ω, T ω * k (Int.fract (X a ω)) ∂P + ∫ ω, k (Int.fract (X a ω)) ^ 2 ∂P := by
    rw [← integral_quad i1 i2 i3]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
  rw [hV, hexp, hTsq, horth k hkm ⟨_, hkb⟩]
  have : 0 ≤ ∫ ω, k (Int.fract (X a ω)) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  linarith

end ResidueVariance
