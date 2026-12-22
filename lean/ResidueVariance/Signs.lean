import Mathlib

/-!
# The rounding inequality on the sign cube

For fixed distances a reflected variable is `1/2 + c * sg`, where `sg = ±1/2` is a fair sign.
We round the sum to the middle of its cell and use Harris's inequality (`fkg` in Mathlib).
-/

open Finset

namespace ResidueVariance

/-- The sawtooth: `fract s - 1/2` off the integers and `0` on them. -/
noncomputable def saw (s : ℝ) : ℝ := s - ((⌊s⌋ : ℝ) + ⌈s⌉) / 2

/-- `1` off the integers and `0` on them. -/
noncomputable def offInt (s : ℝ) : ℝ := (⌈s⌉ : ℝ) - ⌊s⌋

lemma offInt_cases (s : ℝ) : offInt s = 0 ∨ offInt s = 1 := by
  unfold offInt
  have h1 := Int.floor_le_ceil s
  have h2 := Int.ceil_le_floor_add_one s
  have : ⌈s⌉ = ⌊s⌋ ∨ ⌈s⌉ = ⌊s⌋ + 1 := by omega
  rcases this with h | h
  · left; rw [h]; ring
  · right; rw [h]; push_cast; ring

lemma saw_sq_le (s : ℝ) : saw s ^ 2 ≤ 1 / 4 := by
  unfold saw
  have h1 := Int.floor_le s
  have h2 := Int.lt_floor_add_one s
  have h3 := Int.le_ceil s
  have h4 := Int.ceil_lt_add_one s
  nlinarith

variable {n : ℕ}

/-- Harris's inequality for uniform signs. -/
lemma harris (f g : (Fin n → Bool) → ℝ) (hf : Monotone f) (hg : Monotone g) :
    (∑ e, f e) * ∑ e, g e ≤ 2 ^ n * ∑ e, f e * g e := by
  have h := fkg (μ := fun _ : Fin n → Bool => (1 : ℝ)) (f := fun e => f e - f ⊥)
    (g := fun e => g e - g ⊥) (fun _ => zero_le_one) (fun e => sub_nonneg.2 (hf bot_le))
    (fun e => sub_nonneg.2 (hg bot_le)) (fun a b hab => sub_le_sub_right (hf hab) _)
    (fun a b hab => sub_le_sub_right (hg hab) _) (fun _ _ => le_rfl)
  have hc : (∑ _e : Fin n → Bool, (1 : ℝ)) = 2 ^ n := by simp
  simp only [one_mul, hc, sub_mul, mul_sub, sum_sub_distrib, sum_const, card_univ,
    ← mul_sum, ← sum_mul, nsmul_eq_mul] at h
  simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat] at h
  nlinarith

/-- The sign attached to a Boolean, `±1/2`. -/
noncomputable def sg (b : Bool) : ℝ := if b then 1 / 2 else -(1 / 2)

lemma sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]

lemma sg_mono : Monotone sg := by
  intro a b h
  cases a <;> cases b
  · exact le_rfl
  · norm_num [sg]
  · exact absurd h (by decide)
  · exact le_rfl

lemma sum_not (f : (Fin n → Bool) → ℝ) : ∑ e : Fin n → Bool, f (fun i => !e i) = ∑ e, f e :=
  Equiv.sum_comp (Equiv.piCongrRight fun _ : Fin n => Equiv.boolNot) f

lemma sum_eq_zero_of_odd (f : (Fin n → Bool) → ℝ) (h : ∀ e, f (fun i => !e i) = -f e) :
    ∑ e, f e = 0 := by
  have := sum_not f
  simp only [h, sum_neg_distrib] at this
  linarith

/-- Changing one coordinate. -/
lemma sum_sg_mul_sg (i j : Fin n) (hij : i ≠ j) :
    ∑ e : Fin n → Bool, sg (e i) * sg (e j) = 0 := by
  let σ : (Fin n → Bool) ≃ (Fin n → Bool) :=
    Equiv.piCongrRight fun k => if k = i then Equiv.boolNot else Equiv.refl _
  have h := Equiv.sum_comp σ fun e : Fin n → Bool => sg (e i) * sg (e j)
  have h2 : ∀ e, sg (σ e i) * sg (σ e j) = -(sg (e i) * sg (e j)) := by
    intro e
    have hi : σ e i = !e i := by simp [σ]
    have hj : σ e j = e j := by simp [σ, hij.symm]
    rw [hi, hj, sg_not]; ring
  simp only [h2, sum_neg_distrib] at h
  linarith

lemma sum_sg_sq (i : Fin n) : ∑ e : Fin n → Bool, sg (e i) * sg (e i) = 2 ^ n / 4 := by
  have : ∀ e : Fin n → Bool, sg (e i) * sg (e i) = 1 / 4 := by
    intro e; cases e i <;> norm_num [sg]
  simp [this]; ring

lemma sum_total_sg (i : Fin n) :
    ∑ e : Fin n → Bool, (∑ j, sg (e j)) * sg (e i) = 2 ^ n / 4 := by
  simp only [sum_mul]
  rw [sum_comm, sum_eq_single i]
  · exact sum_sg_sq i
  · intro j _ hj; exact sum_sg_mul_sg j i hj
  · simp

/-- The rounding inequality on the sign cube. -/
lemma rounding_cube (c : Fin n → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (i₀ : Fin n)
    (hmin : ∀ i, c i₀ ≤ c i) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ∑ e : Fin n → Bool, ((∑ i, c i * sg (e i)) -
        (1 - t) * saw (n / 2 + ∑ i, c i * sg (e i))) ^ 2 ≤
      2 ^ n * n / 4 - (∑ e : Fin n → Bool, offInt (n / 2 + ∑ i, c i * sg (e i))) / 4
        - t * 2 ^ n / 2 * ∑ i ∈ univ.erase i₀, (1 - c i) + t ^ 2 * 2 ^ n / 4 := by
  classical
  set y : (Fin n → Bool) → ℝ := fun e => ∑ i, c i * sg (e i) with hy
  set U : (Fin n → Bool) → ℝ := fun e => ∑ i, sg (e i) with hU
  set J : (Fin n → Bool) → ℝ := fun e => y e - saw (n / 2 + y e) with hJ
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  -- the number of positive signs
  let m : (Fin n → Bool) → ℤ := fun e => ∑ i, if e i then 1 else 0
  have hm : ∀ e, U e = m e - n / 2 := by
    intro e
    have : ∀ i, sg (e i) = ((if e i then 1 else 0 : ℤ) : ℝ) - 1 / 2 := by
      intro i; cases e i <;> norm_num [sg]
    simp only [hU, m, this, sum_sub_distrib, Int.cast_sum]
    simp; ring
  have hJ' : ∀ e, J e = ((⌊n / 2 + y e⌋ : ℝ) + ⌈n / 2 + y e⌉) / 2 - n / 2 := by
    intro e; simp only [hJ, saw]; ring
  have hyodd : ∀ e, y (fun i => !e i) = -y e := by
    intro e; simp [hy, sg_not]
  have hUodd : ∀ e, U (fun i => !e i) = -U e := by
    intro e; simp [hU, sg_not]
  have hJodd : ∀ e, J (fun i => !e i) = -J e := by
    intro e
    rw [hJ', hJ', hyodd]
    have e1 : (n : ℝ) / 2 + -y e = -(n / 2 + y e) + (n : ℤ) := by push_cast; ring
    rw [e1, Int.floor_add_intCast, Int.ceil_add_intCast, Int.floor_neg, Int.ceil_neg]
    push_cast; ring
  have hymono : Monotone y := fun a b hab =>
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sg_mono (hab i)) (hc0 i)
  have hstep : ∀ a b, a ≤ b → y b - y a ≤ U b - U a := by
    intro a b hab
    simp only [hy, hU, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have := sg_mono (hab i)
    nlinarith [hc1 i]
  have hJmono : Monotone J := by
    intro a b hab
    rw [hJ', hJ']
    have h1 : (n : ℝ) / 2 + y a ≤ n / 2 + y b := by linarith [hymono hab]
    have h2 : (⌊(n : ℝ) / 2 + y a⌋ : ℝ) ≤ ⌊(n : ℝ) / 2 + y b⌋ := by
      exact_mod_cast Int.floor_le_floor h1
    have h3 : (⌈(n : ℝ) / 2 + y a⌉ : ℝ) ≤ ⌈(n : ℝ) / 2 + y b⌉ := by
      exact_mod_cast Int.ceil_le_ceil h1
    linarith
  have hKmono : Monotone fun e => U e - J e := by
    intro a b hab
    have h0 := hstep a b hab
    rw [hm, hm] at h0
    have h1 : (n : ℝ) / 2 + y b ≤ n / 2 + y a + ((m b - m a : ℤ) : ℝ) := by
      push_cast; linarith
    have h2 := Int.floor_le_floor h1
    have h3 := Int.ceil_le_ceil h1
    rw [Int.floor_add_intCast] at h2
    rw [Int.ceil_add_intCast] at h3
    have h2' : (⌊(n : ℝ) / 2 + y b⌋ : ℝ) ≤ ⌊(n : ℝ) / 2 + y a⌋ + (m b - m a) := by
      exact_mod_cast h2
    have h3' : (⌈(n : ℝ) / 2 + y b⌉ : ℝ) ≤ ⌈(n : ℝ) / 2 + y a⌉ + (m b - m a) := by
      exact_mod_cast h3
    change U a - J a ≤ U b - J b
    rw [hJ', hJ', hm, hm]
    linarith
  have hJ0 : ∑ e, J e = 0 := sum_eq_zero_of_odd J hJodd
  have hK0 : ∑ e, (U e - J e) = 0 :=
    sum_eq_zero_of_odd _ fun e => by rw [hUodd, hJodd]; ring
  have hJK : 0 ≤ ∑ e, J e * (U e - J e) := by
    have := harris J (fun e => U e - J e) hJmono hKmono
    rw [hJ0, zero_mul] at this
    exact (mul_nonneg_iff_of_pos_left hN).1 this
  have hsgmono : ∀ i, Monotone fun e : Fin n → Bool => sg (e i) := fun i a b hab => sg_mono (hab i)
  -- the correlations with single signs
  set E : Fin n → ℝ := fun i => ∑ e, J e * sg (e i) with hE
  have hE0 : ∀ i, 0 ≤ E i := by
    intro i
    have := harris J (fun e => sg (e i)) hJmono (hsgmono i)
    rw [hJ0, zero_mul] at this
    exact (mul_nonneg_iff_of_pos_left hN).1 this
  have hE1 : ∀ i, E i ≤ 2 ^ n / 4 := by
    intro i
    have := harris (fun e => U e - J e) (fun e => sg (e i)) hKmono (hsgmono i)
    rw [hK0, zero_mul] at this
    have h2 := (mul_nonneg_iff_of_pos_left hN).1 this
    simp only [sub_mul, sum_sub_distrib] at h2
    have h3 := sum_total_sg i
    simp only [hE]
    linarith
  have hJU : ∑ e, J e * U e = ∑ i, E i := by
    simp only [hU, hE, mul_sum]; exact sum_comm
  have hJy : ∑ e, J e * y e = ∑ i, c i * E i := by
    simp only [hy, hE, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun e _ => by ring
  have hUU : ∑ e, U e * U e = 2 ^ n * n / 4 := by
    have : ∑ e, U e * U e = ∑ i, ∑ e, U e * sg (e i) := by
      rw [sum_comm]; exact sum_congr rfl fun e _ => by rw [← mul_sum]
    rw [this]
    simp only [hU, sum_total_sg]; simp; ring
  set O : ℝ := ∑ e, offInt (n / 2 + y e) with hO
  have hOle : O ≤ 2 ^ n := by
    have : O ≤ ∑ _e : Fin n → Bool, (1 : ℝ) :=
      sum_le_sum fun e _ => by rcases offInt_cases (n / 2 + y e) with h | h <;> rw [h]; norm_num
    simpa using this
  have hKK : O / 4 ≤ ∑ e, (U e - J e) ^ 2 := by
    rw [hO, sum_div]
    refine sum_le_sum fun e _ => ?_
    rcases offInt_cases (n / 2 + y e) with h | h
    · rw [h, zero_div]; exact sq_nonneg _
    · rw [h]
      have h' : (⌈(n : ℝ) / 2 + y e⌉ : ℝ) = ⌊(n : ℝ) / 2 + y e⌋ + 1 := by
        unfold offInt at h; linarith
      rw [hJ', hm, h']
      have key : (1 : ℝ) ≤ (2 * (m e - ⌊(n : ℝ) / 2 + y e⌋) - 1) ^ 2 := by
        have : (1 : ℤ) ≤ (2 * (m e - ⌊(n : ℝ) / 2 + y e⌋) - 1) ^ 2 := by
          have hne : 2 * (m e - ⌊(n : ℝ) / 2 + y e⌋) - 1 ≠ 0 := by omega
          have := sq_pos_of_ne_zero hne
          omega
        exact_mod_cast this
      nlinarith
  set Q : ℝ := 2 ^ n * n / 4 - O / 4 with hQ
  have hEQ : ∑ i, E i ≤ Q := by
    have : ∑ e, U e * U e - ∑ e, (U e - J e) ^ 2 - ∑ e, J e * U e = ∑ e, J e * (U e - J e) := by
      simp only [← sum_sub_distrib]; exact sum_congr rfl fun e _ => by ring
    linarith
  have hJJ : ∑ e, J e ^ 2 ≤ Q := by
    have : ∑ e, J e * U e - ∑ e, J e ^ 2 = ∑ e, J e * (U e - J e) := by
      simp only [← sum_sub_distrib]; exact sum_congr rfl fun e _ => by ring
    linarith
  have hcard : (∑ _i ∈ univ.erase i₀, (1 : ℝ)) = n - 1 := by
    have := add_sum_erase univ (fun _ : Fin n => (1 : ℝ)) (mem_univ i₀)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this ⊢
    linarith
  have hfill : ∑ i, c i * E i ≤ Q - 2 ^ n / 4 * ∑ i ∈ univ.erase i₀, (1 - c i) := by
    have h1 : ∑ i, c i * E i = c i₀ * ∑ i, E i + ∑ i ∈ univ.erase i₀, (c i - c i₀) * E i := by
      have e1 := add_sum_erase univ (fun i => c i * E i) (mem_univ i₀)
      have e2 := add_sum_erase univ E (mem_univ i₀)
      have e3 : ∑ i ∈ univ.erase i₀, c i * E i =
          c i₀ * ∑ i ∈ univ.erase i₀, E i + ∑ i ∈ univ.erase i₀, (c i - c i₀) * E i := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      linear_combination e3 - e1 + c i₀ * e2
    have h2 : ∑ i ∈ univ.erase i₀, (c i - c i₀) * E i ≤
        ∑ i ∈ univ.erase i₀, (c i - c i₀) * (2 ^ n / 4) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hE1 i) (sub_nonneg.2 (hmin i))
    have h3 : ∑ i ∈ univ.erase i₀, (c i - c i₀) * (2 ^ n / 4) =
        2 ^ n / 4 * ((1 - c i₀) * (n - 1) - ∑ i ∈ univ.erase i₀, (1 - c i)) := by
      rw [← hcard, mul_sum, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have h4 := mul_le_mul_of_nonneg_left hEQ (hc0 i₀)
    have h5 : 2 ^ n / 4 * ((n : ℝ) - 1) ≤ Q := by rw [hQ]; linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 (hc1 i₀))
    rw [h1]
    nlinarith
  have hvv : ∑ e, saw (n / 2 + y e) ^ 2 ≤ 2 ^ n / 4 := by
    have : ∑ e, saw (n / 2 + y e) ^ 2 ≤ ∑ _e : Fin n → Bool, (1 / 4 : ℝ) :=
      sum_le_sum fun e _ => saw_sq_le _
    refine this.trans (le_of_eq ?_)
    simp; ring
  have hexp : ∑ e, (y e - (1 - t) * saw (n / 2 + y e)) ^ 2 =
      (1 - 2 * t) * ∑ e, J e ^ 2 + 2 * t * ∑ e, J e * y e
        + t ^ 2 * ∑ e, saw (n / 2 + y e) ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by simp only [hJ]; ring
  change ∑ e, (y e - (1 - t) * saw (n / 2 + y e)) ^ 2 ≤ _
  rw [hexp, hJy]
  have k1 := mul_le_mul_of_nonneg_left hJJ (by linarith : (0 : ℝ) ≤ 1 - 2 * t)
  have k2 := mul_le_mul_of_nonneg_left hfill (by linarith : (0 : ℝ) ≤ 2 * t)
  have k3 := mul_le_mul_of_nonneg_left hvv (sq_nonneg t)
  nlinarith

end ResidueVariance
