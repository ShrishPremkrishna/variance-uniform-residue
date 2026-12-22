import Mathlib

/-!
# Statement

Independent random variables `X 0, …, X (n-1)` take values in `[0, 1]` and have sum `S`. Let `R`
be the fractional part of `S`. Theorem 1 of the paper bounds the mean of the conditional variance
of `S` given `R` when `R` is uniformly distributed. There are two cases: all variables are
multiples of `1 / r`, or they are arbitrary. This file states both and contains no proofs.
-/

open MeasureTheory ProbabilityTheory

namespace ResidueVariance

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- The sum `S`. -/
def total (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ := ∑ i, X i ω

/-- The residue `R`, the fractional part of `S`. -/
noncomputable def residue (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ := Int.fract (total X ω)

/-- `E Var(S | R)`, the expectation of the conditional variance of `S` given `R`. -/
noncomputable def meanCondVar (P : Measure Ω) (X : Fin n → Ω → ℝ) : ℝ :=
  ∫ ω, (Var[total X; P | MeasurableSpace.comap (residue X) inferInstance]) ω ∂P

/-- The distance of `x ∈ [0, 1]` from the endpoints `0` and `1`. -/
noncomputable def endDist (x : ℝ) : ℝ := min x (1 - x)

/-- `D`, the expectation of the sum of all distances from the endpoints except the largest. -/
noncomputable def spread (P : Measure Ω) (X : Fin n → Ω → ℝ) : ℝ :=
  ∫ ω, (∑ i, endDist (X i ω) - ⨆ i, endDist (X i ω)) ∂P

/-- The function `Ψ` of the paper. -/
noncomputable def Psi (x : ℝ) : ℝ := if x ≤ 1 / 4 then x ^ 2 else x / 2 - 1 / 16

/-- The variables are independent with values in `[0, 1]`. -/
structure Admissible (P : Measure Ω) (X : Fin n → Ω → ℝ) : Prop where
  measurable : ∀ i, Measurable (X i)
  independent : iIndepFun X P
  mem : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1

/-- `Y` is uniform on `{0, 1/r, …, (r-1)/r}`. -/
def UniformOnGrid (P : Measure Ω) (r : ℕ) (Y : Ω → ℝ) : Prop :=
  ∀ j < r, P.real {ω | Y ω = (j : ℝ) / r} = 1 / r

/-- `Y` is uniform on `[0, 1)`. -/
def UniformOnInterval (P : Measure Ω) (Y : Ω → ℝ) : Prop :=
  P.map Y = volume.restrict (Set.Ico (0 : ℝ) 1)

/-- `Y` is `0` or `1` with probability `1/2` each. -/
def FairBit (P : Measure Ω) (Y : Ω → ℝ) : Prop :=
  P.real {ω | Y ω = 0} = 1 / 2 ∧ P.real {ω | Y ω = 1} = 1 / 2

/-- **Theorem 1, grid case.** If every variable is a multiple of `1 / r` and the residue is uniform
on the grid, then `E Var(S | R) ≤ (n - 1 + 1/r) / 4 - ∑ (E X i - 1/2)² - Ψ(D)`. Moreover
`E Var(S | R) = (n - 1 + 1/r) / 4` holds exactly when, for some `a`, all other variables are fair
bits and `X a` has mean `1/2` and is uniform modulo `1`. -/
def GridStatement : Prop :=
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n r : ℕ) (X : Fin n → Ω → ℝ), 2 ≤ r → Admissible P X →
    (∀ i ω, ∃ k : ℕ, X i ω = (k : ℝ) / r) → UniformOnGrid P r (residue X) →
    meanCondVar P X ≤
        ((n : ℝ) - 1 + 1 / r) / 4 - ∑ i, (∫ ω, X i ω ∂P - 1 / 2) ^ 2 - Psi (spread P X) ∧
      (meanCondVar P X = ((n : ℝ) - 1 + 1 / r) / 4 ↔
        ∃ a, (∀ i ≠ a, FairBit P (X i)) ∧ ∫ ω, X a ω ∂P = 1 / 2 ∧
          UniformOnGrid P r fun ω => Int.fract (X a ω))

/-- **Theorem 1, interval case.** The same with `1 / r` replaced by `0`, for arbitrary variables
with values in `[0, 1]` whose sum is uniform modulo `1`. -/
def IntervalStatement : Prop :=
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (X : Fin n → Ω → ℝ), Admissible P X → UniformOnInterval P (residue X) →
    meanCondVar P X ≤
        ((n : ℝ) - 1) / 4 - ∑ i, (∫ ω, X i ω ∂P - 1 / 2) ^ 2 - Psi (spread P X) ∧
      (meanCondVar P X = ((n : ℝ) - 1) / 4 ↔
        ∃ a, (∀ i ≠ a, FairBit P (X i)) ∧ ∫ ω, X a ω ∂P = 1 / 2 ∧
          UniformOnInterval P fun ω => Int.fract (X a ω))

end ResidueVariance
