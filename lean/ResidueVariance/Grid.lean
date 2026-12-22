import ResidueVariance.Model

/-! # The uniform law on `{0, 1/r, …, (r-1)/r}` -/

open Finset MeasureTheory ProbabilityTheory

namespace ResidueVariance

/-- The grid. -/
def gridSet (r : ℕ) : Set ℝ := {x | ∃ j < r, x = (j : ℝ) / r}

/-- The nontrivial frequencies. -/
noncomputable def freq (r : ℕ) : Finset ℤ := (Finset.Ioo 0 r).image fun m : ℕ => (m : ℤ)

lemma grid_inj {r : ℕ} (hr : 0 < r) : Function.Injective fun j : ℕ => (j : ℝ) / r := by
  intro a b h
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have : (a : ℝ) = b := by simpa [div_left_inj₀ hr'] using h
  exact_mod_cast this

lemma gridSet_eq (r : ℕ) : gridSet r = ↑((range r).image fun j : ℕ => (j : ℝ) / r) := by
  ext x; simp [gridSet, eq_comm]

lemma integral_grid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {r : ℕ} (hr : 0 < r)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ gridSet r) (f : ℝ → E) :
    ∫ x, f x ∂ν = ∑ j ∈ range r, ν.real {(j : ℝ) / r} • f ((j : ℝ) / r) := by
  classical
  rw [gridSet_eq] at hν
  rw [← Measure.restrict_eq_self_of_ae_mem hν, setIntegral_finset _ ?_,
    sum_image fun a _ b _ h => grid_inj hr h]
  · refine sum_congr rfl fun j hj => ?_
    rw [Measure.restrict_eq_self_of_ae_mem hν]
  · exact IntegrableOn.of_finite (Finset.finite_toSet _)
  
lemma ch_pow (k : ℤ) (x : ℝ) (m : ℕ) : ch k x ^ m = ch (m * k) x := by
  unfold ch; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring

/-- Orthogonality of characters. -/
lemma sum_ch {r : ℕ} (hr : 0 < r) (m : ℤ) :
    ∑ k ∈ range r, ch k ((m : ℝ) / r) = if (r : ℤ) ∣ m then (r : ℂ) else 0 := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have h1 : ∀ k ∈ range r, ch k ((m : ℝ) / r) = ch 1 ((m : ℝ) / r) ^ k := fun k _ => by
    rw [ch_pow, mul_one]
  rw [sum_congr rfl h1]
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    have : (((r : ℤ) * c : ℤ) : ℝ) / r = (c : ℤ) := by push_cast; field_simp
    rw [this, ch_int]; simp
  · have hne : ch 1 ((m : ℝ) / r) ≠ 1 := by
      intro h1
      unfold ch at h1
      obtain ⟨c, hc⟩ := Complex.exp_eq_one_iff.1 h1
      apply h
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
      have h2 : -((m : ℂ) / r) = c := by
        apply mul_right_cancel₀ hpi
        rw [← hc]; push_cast; ring
      have h3 : (m : ℂ) = ((r * -c : ℤ) : ℂ) := by
        push_cast; rw [← h2]; field_simp
      exact ⟨-c, by exact_mod_cast h3⟩
    have hp : ch 1 ((m : ℝ) / r) ^ r = 1 := by
      rw [ch_pow, mul_one]
      have : ch ((r : ℕ) : ℤ) ((m : ℝ) / r) = ch 1 ((m : ℤ) : ℝ) := by
        unfold ch; congr 1; push_cast; field_simp
      rw [this, ch_int]
    rw [geom_sum_eq hne, hp, sub_self, zero_div]

lemma ch_mul_conj (k : ℤ) (x y : ℝ) : ch k x * (starRingEnd ℂ) (ch k y) = ch k (x - y) := by
  have h : (starRingEnd ℂ) (ch k y) = ch k (-y) := by
    rw [ch_eq, ch_eq]
    apply Complex.ext
    · simp only [Complex.conj_re]; rw [mul_neg, Real.cos_neg]
    · simp only [Complex.conj_im]; rw [mul_neg, Real.sin_neg]
  rw [h, ← ch_add, sub_eq_add_neg]

lemma sum_ch_sub {r : ℕ} (hr : 0 < r) {i j : ℕ} (hi : i < r) (hj : j < r) :
    ∑ k ∈ range r, ch k ((i : ℝ) / r - (j : ℝ) / r) = if i = j then (r : ℂ) else 0 := by
  have h := sum_ch hr ((i : ℤ) - j)
  have e : (((i : ℤ) - j : ℤ) : ℝ) / r = (i : ℝ) / r - (j : ℝ) / r := by push_cast; ring
  rw [e] at h
  rw [h]
  congr 1
  rw [eq_iff_iff]
  constructor
  · intro hd
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega
  · rintro rfl; simp

lemma ch_zero (x : ℝ) : ch 0 x = 1 := by simp [ch]

lemma range_eq_insert {r : ℕ} (hr : 0 < r) : range r = insert 0 (Finset.Ioo 0 r) := by
  ext x; simp; omega

theorem gridModel {r : ℕ} (hr : 2 ≤ r) (u : Measure ℝ) [IsProbabilityMeasure u]
    (hs : ∀ᵐ x ∂u, x ∈ gridSet r) (hu : ∀ j < r, u.real {(j : ℝ) / r} = 1 / r) :
    Model u (freq r) (gridSet r) := by
  classical
  have hr0 : 0 < r := by omega
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hint : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E),
      ∫ x, f x ∂u = (1 / r : ℝ) • ∑ j ∈ range r, f ((j : ℝ) / r) := by
    intro E _ _ _ f
    rw [integral_grid hr0 u hs f, smul_sum]
    exact sum_congr rfl fun j hj => by rw [hu j (mem_range.1 hj)]
  refine ⟨inferInstance, ?_, ?_, hs, ?_, ?_, ?_⟩
  · rw [gridSet_eq]; exact Finset.measurableSet _
  · rintro x ⟨j, hj, rfl⟩
    have hj' : (j : ℝ) < r := by exact_mod_cast hj
    exact ⟨by positivity, by rw [div_lt_one (by positivity)]; exact hj'⟩
  · intro k hk
    simp only [freq, coe_image, Set.mem_image, mem_coe, mem_Ioo] at hk
    obtain ⟨m, ⟨h0, h1⟩, rfl⟩ := hk
    rw [hint]
    have h2 : ∀ j ∈ range r, ch (m : ℕ) ((j : ℝ) / r) = ch (j : ℕ) (((m : ℤ) : ℝ) / r) := by
      intro j _; unfold ch; congr 1; push_cast; ring
    rw [sum_congr rfl h2, sum_ch hr0, ite_eq_right, smul_zero]
    intro hd
    have := Int.le_of_dvd (by exact_mod_cast h0) hd
    omega
  · intro φ _ _ h0
    have hc : ∀ k : ℕ, ∫ x, (φ x : ℂ) * ch k x ∂u =
        (1 / r : ℂ) * ∑ j ∈ range r, (φ ((j : ℝ) / r) : ℂ) * ch k ((j : ℝ) / r) := fun k => by
      rw [hint, Complex.real_smul]; push_cast; rfl
    have hz : ∫ x, (φ x : ℂ) * ch (0 : ℕ) x ∂u = 0 := by
      have : ∀ x, (φ x : ℂ) * ch (0 : ℕ) x = φ x := fun x => by
        rw [Nat.cast_zero, ch_zero, mul_one]
      simp only [this]
      rw [integral_complex_ofReal, h0, Complex.ofReal_zero]
    have hfull : ∑ k ∈ range r, ‖∫ x, (φ x : ℂ) * ch k x ∂u‖ ^ 2 = ∫ x, φ x ^ 2 ∂u := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_sum]
      have h1 : ∀ k ∈ range r, ((‖∫ x, (φ x : ℂ) * ch k x ∂u‖ ^ 2 : ℝ) : ℂ) =
          (1 / r : ℂ) ^ 2 * ∑ i ∈ range r, ∑ j ∈ range r, (φ ((i : ℝ) / r) : ℂ) * φ ((j : ℝ) / r) *
            ch k ((i : ℝ) / r - (j : ℝ) / r) := by
        intro k _
        rw [Complex.ofReal_pow, ← Complex.mul_conj', hc, map_mul, map_sum, mul_mul_mul_comm,
          sum_mul_sum]
        have : (starRingEnd ℂ) (1 / (r : ℂ)) = 1 / r := by simp
        rw [this, ← sq]
        congr 1
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [map_mul, Complex.conj_ofReal, ← ch_mul_conj]; ring
      rw [sum_congr rfl h1, ← mul_sum, sum_comm]
      have h2 : ∀ i ∈ range r, ∑ k ∈ range r, ∑ j ∈ range r, (φ ((i : ℝ) / r) : ℂ) *
          φ ((j : ℝ) / r) * ch k ((i : ℝ) / r - (j : ℝ) / r) = r * (φ ((i : ℝ) / r) : ℂ) ^ 2 := by
        intro i hi
        rw [sum_comm, sum_eq_single i]
        · rw [← mul_sum, sum_ch_sub hr0 (mem_range.1 hi) (mem_range.1 hi), ite_eq_left rfl]; ring
        · intro j hj hij
          rw [← mul_sum, sum_ch_sub hr0 (mem_range.1 hi) (mem_range.1 hj), ite_eq_right hij.symm, mul_zero]
        · intro h; exact absurd hi h
      rw [sum_congr rfl h2, ← mul_sum, hint, smul_eq_mul]
      push_cast
      field_simp
    rw [range_eq_insert hr0, sum_insert (by simp), hz] at hfull
    have hfin : ∑ k ∈ freq r, ‖∫ x, (φ x : ℂ) * ch k x ∂u‖ ^ 2 = ∫ x, φ x ^ 2 ∂u := by
      rw [freq, sum_image fun a _ b _ h => by exact_mod_cast h]
      rw [← hfull]; simp
    rw [← hfin]
    exact Finset.hasSum (freq r) fun k => ‖∫ x, (φ x : ℂ) * ch k x ∂u‖ ^ 2
  · intro ν hν hνs hνc
    have := hν
    have hp : ∀ l < r, ν.real {(l : ℝ) / r} = 1 / r := by
      intro l hl
      have h1 : ∑ k ∈ range r, (∫ x, ch k x ∂ν) * (starRingEnd ℂ) (ch k ((l : ℝ) / r)) =
          r * (ν.real {(l : ℝ) / r} : ℂ) := by
        have h2 : ∀ k ∈ range r, (∫ x, ch k x ∂ν) * (starRingEnd ℂ) (ch k ((l : ℝ) / r)) =
            ∑ j ∈ range r, (ν.real {(j : ℝ) / r} : ℂ) * ch k ((j : ℝ) / r - (l : ℝ) / r) := by
          intro k _
          rw [integral_grid hr0 ν hνs, sum_mul]
          refine sum_congr rfl fun j _ => ?_
          rw [Complex.real_smul, mul_assoc, ch_mul_conj]
        rw [sum_congr rfl h2, sum_comm, sum_eq_single l]
        · rw [← mul_sum, sum_ch_sub hr0 hl hl, ite_eq_left rfl, mul_comm]
        · intro j hj hjl
          rw [← mul_sum, sum_ch_sub hr0 (mem_range.1 hj) hl, ite_eq_right hjl, mul_zero]
        · intro h; exact absurd (mem_range.2 hl) h
      rw [range_eq_insert hr0, sum_insert (by simp), sum_eq_zero, Nat.cast_zero] at h1
      · simp only [ch_zero] at h1
        simp only [integral_const, probReal_univ, one_smul, map_one, mul_one, add_zero] at h1
        have h3 : (1 : ℝ) = r * ν.real {(l : ℝ) / r} := by exact_mod_cast h1
        rw [eq_div_iff hrR, mul_comm]; exact h3.symm
      · intro k hk
        rw [hνc k (by simp only [freq, coe_image]; exact ⟨k, hk, rfl⟩), zero_mul]
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_grid hr0 ν hνs, integral_grid hr0 u hs]
    exact sum_congr rfl fun j hj => by rw [hp j (mem_range.1 hj), hu j (mem_range.1 hj)]

/-- The mean of the uniform law on the grid. -/
lemma grid_mean {r : ℕ} (hr : 2 ≤ r) (u : Measure ℝ) [IsProbabilityMeasure u]
    (hs : ∀ᵐ x ∂u, x ∈ gridSet r) (hu : ∀ j < r, u.real {(j : ℝ) / r} = 1 / r) :
    ∫ x, x ∂u = (1 - 1 / r) / 2 := by
  have hr0 : 0 < r := by omega
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
  rw [integral_grid hr0 u hs]
  have h1 : ∀ j ∈ range r, u.real {(j : ℝ) / r} • ((j : ℝ) / r) = (1 / r ^ 2 : ℝ) * j := fun j hj => by
    rw [hu j (mem_range.1 hj), smul_eq_mul]; field_simp
  rw [sum_congr rfl h1, ← mul_sum]
  have h2 : (∑ j ∈ range r, (j : ℝ)) * 2 = r * (r - 1) := by
    have := Finset.sum_range_id_mul_two r
    have h3 : ((∑ j ∈ range r, j : ℕ) : ℝ) * 2 = r * ((r - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub hr0] at h3; push_cast at h3; exact h3
  have h4 : (∑ j ∈ range r, (j : ℝ)) = r * (r - 1) / 2 := by linarith
  rw [h4]; field_simp

end ResidueVariance
