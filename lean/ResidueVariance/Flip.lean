import ResidueVariance.Signs
import ResidueVariance.Statement

/-! # The rounding inequality for reflected points -/

open Finset

namespace ResidueVariance

/-- Reflection about `1/2`, or not, according to a sign. -/
noncomputable def refl (b : Bool) (x : ℝ) : ℝ := if b then x else 1 - x

/-- The sum after some of the variables are reflected. -/
noncomputable def flipSum {n : ℕ} (e : Fin n → Bool) (x : Fin n → ℝ) : ℝ := ∑ i, refl (e i) (x i)

lemma rounding_point {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ∑ e : Fin n → Bool, (flipSum e x - n / 2 - (1 - t) * saw (flipSum e x)) ^ 2 ≤
      2 ^ n * n / 4 - (∑ e : Fin n → Bool, offInt (flipSum e x)) / 4
        - t * 2 ^ n * (∑ i, endDist (x i) - ⨆ i, endDist (x i)) + t ^ 2 * 2 ^ n / 4 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [flipSum, saw, offInt]; positivity
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => endDist (x i)
  have hsup : (⨆ i, endDist (x i)) = endDist (x i₀) :=
    le_antisymm (ciSup_le hi₀) (le_ciSup (Set.finite_range fun i => endDist (x i)).bddAbove i₀)
  have hd0 : ∀ i, 0 ≤ endDist (x i) := fun i => le_min (hx i).1 (sub_nonneg.2 (hx i).2)
  have hd1 : ∀ i, endDist (x i) ≤ 1 / 2 := fun i => by
    unfold endDist
    rcases le_total (x i) (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  let σ : (Fin n → Bool) ≃ (Fin n → Bool) :=
    Equiv.piCongrRight fun i => if 1 / 2 ≤ x i then Equiv.refl _ else Equiv.boolNot
  have hσ : ∀ e, flipSum (σ e) x = n / 2 + ∑ i, (1 - 2 * endDist (x i)) * sg (e i) := by
    intro e
    have : ∀ i, refl (σ e i) (x i) = 1 / 2 + (1 - 2 * endDist (x i)) * sg (e i) := by
      intro i
      by_cases h : 1 / 2 ≤ x i
      · have h1 : σ e i = e i := by simp only [σ, Equiv.piCongrRight_apply, Pi.map_apply]; rw [ite_eq_left h]; rfl
        have h2 : endDist (x i) = 1 - x i := min_eq_right (by linarith)
        rw [h1, h2]; cases e i <;> simp [refl, sg] <;> ring
      · have h1 : σ e i = !e i := by simp only [σ, Equiv.piCongrRight_apply, Pi.map_apply]; rw [ite_eq_right h]; rfl
        have h2 : endDist (x i) = x i := min_eq_left (by linarith)
        rw [h1, h2]; cases e i <;> simp [refl, sg] <;> ring
    simp only [flipSum, this, sum_add_distrib]
    simp; ring
  have h := rounding_cube (fun i => 1 - 2 * endDist (x i)) (fun i => by linarith [hd1 i])
    (fun i => by linarith [hd0 i]) i₀ (fun i => by linarith [hi₀ i]) t ht0 ht1
  rw [← Equiv.sum_comp σ, ← Equiv.sum_comp σ fun e => offInt (flipSum e x)]
  simp only [hσ]
  have e1 : ∀ e : Fin n → Bool, (n : ℝ) / 2 + ∑ i, (1 - 2 * endDist (x i)) * sg (e i) - n / 2 =
      ∑ i, (1 - 2 * endDist (x i)) * sg (e i) := fun e => by ring
  have e2 : ∑ i ∈ univ.erase i₀, (1 - (1 - 2 * endDist (x i))) =
      2 * (∑ i, endDist (x i) - endDist (x i₀)) := by
    rw [← add_sum_erase univ (fun i => endDist (x i)) (mem_univ i₀), add_sub_cancel_left, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [e1]
  rw [hsup]
  rw [e2] at h
  refine h.trans (le_of_eq ?_)
  ring

end ResidueVariance
