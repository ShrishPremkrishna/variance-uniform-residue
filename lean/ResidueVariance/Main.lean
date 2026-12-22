import ResidueVariance.Equality
import ResidueVariance.Grid
import ResidueVariance.Interval

/-! # Theorem 1 -/

open Finset MeasureTheory ProbabilityTheory

namespace ResidueVariance

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

/-- Both cases of the theorem, for a law `u` of the residue covered by `Model`. -/
theorem general {u : Measure ℝ} {K : Set ℤ} {G : Set ℝ} (hu : Model u K G)
    (hu0 : u.real {0} < 1) (humean : ∫ x, x ∂u = (1 - u.real {0}) / 2)
    {X : Fin n → Ω → ℝ} (h : Admissible P X) (hR : P.map (residue X) = u)
    (hG : ∀ e ω, Int.fract (total (flip e X) ω) ∈ G) :
    meanCondVar P X ≤ ((n : ℝ) - 1 + u.real {0}) / 4 - ∑ i, (∫ ω, X i ω ∂P - 1 / 2) ^ 2
        - Psi (spread P X) ∧
      (meanCondVar P X = ((n : ℝ) - 1 + u.real {0}) / 4 ↔
        ∃ a, (∀ i ≠ a, FairBit P (X i)) ∧ ∫ ω, X a ω ∂P = 1 / 2 ∧
          P.map (fun ω => Int.fract (X a ω)) = u) := by
  have := hu.prob
  have hmain : meanCondVar P X ≤ ((n : ℝ) - 1 + u.real {0}) / 4 -
      ∑ i, (∫ ω, X i ω ∂P - 1 / 2) ^ 2 - Psi (spread P X) := by
    obtain ⟨t, h0, h1, ht⟩ := Psi_attained (spread P X) (spread_nonneg h)
    have := main_bound hu h hR hG t h0 h1
    rw [ht] at this
    exact this
  refine ⟨hmain, fun heq => ?_, ?_⟩
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exfalso
        have h0 : residue X = fun _ => (0 : ℝ) := by ext ω; simp [residue, total]
        have : u.real {0} = 1 := by
          rw [← hR, h0, map_measureReal_apply measurable_const (measurableSet_singleton 0)]
          simp
        linarith
      · exact hn
    obtain ⟨a, ha, hma⟩ := equality_forward h hn (by linarith)
    refine ⟨a, ha, hma, ?_⟩
    rw [← hR]
    refine Measure.map_congr ?_
    filter_upwards [residue_ae a fun i hi => ae_01_of_fairBit (h.measurable i) (ha i hi)] with ω hω
    exact hω.symm
  · rintro ⟨a, ha, hma, hmap⟩
    have h1 := equality_backward h humean a ha hma hmap
    have h2 : 0 ≤ ∑ i, (∫ ω, X i ω ∂P - 1 / 2) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    have h3 := Psi_nonneg (spread P X)
    linarith

/-- A sum of integer multiples of `1/r` has its fractional part on the grid. -/
lemma fract_mem_grid {r : ℕ} (hr : 0 < r) {x : ℝ} (hx : ∃ m : ℤ, x = (m : ℝ) / r) :
    Int.fract x ∈ gridSet r := by
  obtain ⟨m, rfl⟩ := hx
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have h0 := Int.emod_nonneg m hr'
  have h1 := Int.emod_lt_of_pos m (by exact_mod_cast hr : (0 : ℤ) < r)
  refine ⟨(m % r).toNat, by omega, ?_⟩
  have hcast : (((m % r).toNat : ℕ) : ℝ) = ((m % r : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h0
  rw [hcast, Int.fract_eq_iff]
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨by have : (0 : ℝ) ≤ ((m % r : ℤ) : ℝ) := by exact_mod_cast h0
             positivity, ?_, m / r, ?_⟩
  · rw [div_lt_one hr0]; exact_mod_cast h1
  · have h2 : (m : ℝ) = r * ((m / r : ℤ) : ℝ) + ((m % r : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_add_emod m r).symm
    rw [← sub_div, div_eq_iff hrR]; linarith

/-- **Theorem 1 on the grid.** -/
theorem grid_theorem : GridStatement := by
  intro Ω _ P _ n r X hr h hX hu
  have hr0 : 0 < r := by omega
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hRm : Measurable (residue X) := measurable_fract.comp (measurable_total h.measurable)
  have hG : ∀ e ω, Int.fract (total (flip e X) ω) ∈ gridSet r := by
    intro e ω
    refine fract_mem_grid hr0 ?_
    have h1 : ∀ i, ∃ m : ℤ, flip e X i ω = (m : ℝ) / r := by
      intro i
      obtain ⟨k, hk⟩ := hX i ω
      unfold flip refl
      split_ifs
      · exact ⟨k, by rw [hk]; push_cast; rfl⟩
      · exact ⟨r - k, by rw [hk]; push_cast; field_simp⟩
    choose m hm using h1
    exact ⟨∑ i, m i, by unfold total; simp only [hm]; rw [← sum_div]; push_cast; rfl⟩
  have hGr : ∀ ω, residue X ω ∈ gridSet r := by
    intro ω
    have := hG (fun _ => true) ω
    simpa [flip, refl, residue, total] using this
  have hp : IsProbabilityMeasure (P.map (residue X)) :=
    probMap hRm
  have hs : ∀ᵐ x ∂P.map (residue X), x ∈ gridSet r := by
    refine (ae_map_iff hRm.aemeasurable ?_).2 (Filter.Eventually.of_forall hGr)
    change MeasurableSet (gridSet r)
    rw [gridSet_eq]; exact Finset.measurableSet _
  have hreal : ∀ j < r, (P.map (residue X)).real {(j : ℝ) / r} = 1 / r := fun j hj => by
    rw [map_measureReal_apply hRm (measurableSet_singleton _)]; exact hu j hj
  have hz : (P.map (residue X)).real {0} = 1 / r := by simpa using hreal 0 hr0
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hmodel := gridModel hr _ hs hreal
  have key := general hmodel
    (by rw [hz, div_lt_one (by positivity)]; linarith)
    (by rw [hz]; exact grid_mean hr _ hs hreal) h rfl hG
  rw [hz] at key
  refine ⟨key.1, key.2.trans (exists_congr fun a => and_congr_right fun _ => and_congr_right fun _ => ?_)⟩
  have hfm : Measurable fun ω => Int.fract (X a ω) := measurable_fract.comp (h.measurable a)
  constructor
  · intro hmap j hj
    rw [← hreal j hj, ← hmap, map_measureReal_apply hfm (measurableSet_singleton _)]; rfl
  · intro hun
    have : IsProbabilityMeasure (P.map fun ω => Int.fract (X a ω)) :=
      probMap hfm
    have hs' : ∀ᵐ x ∂P.map fun ω => Int.fract (X a ω), x ∈ gridSet r := by
      refine (ae_map_iff hfm.aemeasurable hmodel.meas).2 (Filter.Eventually.of_forall fun ω => ?_)
      obtain ⟨k, hk⟩ := hX a ω
      exact fract_mem_grid hr0 ⟨k, by rw [hk]; push_cast; rfl⟩
    refine hmodel.unique _ inferInstance hs' (gridModel hr _ hs' fun j hj => ?_).coef
    rw [map_measureReal_apply hfm (measurableSet_singleton _)]; exact hun j hj

/-- **Theorem 1 on the interval.** -/
theorem interval_theorem : IntervalStatement := by
  intro Ω _ P _ n X h hu
  have key := general intervalModel (by rw [unifI_zero]; norm_num)
    (by rw [unifI_zero]; exact unifI_mean) h hu
    fun e ω => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rw [unifI_zero, add_zero] at key
  exact key

end ResidueVariance
