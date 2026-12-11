import Mathlib

open MeasureTheory

noncomputable def FoxHZeroCount.gammaQuot {p q : ℕ}
    (A : Fin p → ℝ) (B : Fin q → ℝ) (a : Fin p → ℝ) (b : Fin q → ℝ)
    (s : ℂ) : ℂ :=
  (∏ i, Complex.Gamma ((A i : ℂ) * s + (a i : ℂ))) /
    (∏ j, Complex.Gamma ((B j : ℂ) * s + (b j : ℂ)))

noncomputable def FoxHZeroCount.radius {p q : ℕ} (A : Fin p → ℝ) (B : Fin q → ℝ) : ℝ :=
  (∏ i, A i ^ A i) / (∏ j, B j ^ B j)

noncomputable def FoxHZeroCount.excess {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) : ℝ :=
  (∑ j, b j) - (∑ i, a i) + ((p : ℝ) - (q : ℝ)) / 2

/-- The left loop of Equation Twenty One with heights minus one and one and right edge one. -/
noncomputable def FoxHZeroCount.leftLoop {p q : ℕ}
    (A : Fin p → ℝ) (B : Fin q → ℝ) (a : Fin p → ℝ) (b : Fin q → ℝ)
    (x : ℝ) : ℂ :=
  let f : ℂ → ℂ := fun s => (x : ℂ) ^ (-s) * FoxHZeroCount.gammaQuot A B a b s
  Filter.limUnder Filter.atTop (fun R : ℝ =>
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ((∫ t in -R..1, f ((t : ℂ) - Complex.I)) +
        Complex.I * (∫ t in -1..1, f (1 + (t : ℂ) * Complex.I)) +
        (∫ t in 1..(-R), f ((t : ℂ) + Complex.I))))

/-- The upward vertical contour for positive excess, and the left loop for zero excess. -/
noncomputable def FoxHZeroCount.foxH {p q : ℕ}
    (A : Fin p → ℝ) (B : Fin q → ℝ) (a : Fin p → ℝ) (b : Fin q → ℝ)
    (x : ℝ) : ℂ :=
  if 1 < FoxHZeroCount.excess a b then
    mellinInv 1 (FoxHZeroCount.gammaQuot A B a b) x
  else if 0 < FoxHZeroCount.excess a b then
    Filter.limUnder Filter.atTop (fun R : ℝ =>
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t in -R..R,
          let s : ℂ := 1 + (t : ℂ) * Complex.I
          (x : ℂ) ^ (-s) * FoxHZeroCount.gammaQuot A B a b s))
  else
    FoxHZeroCount.leftLoop A B a b x

noncomputable def FoxHZeroCount.control {p q : ℕ}
    (A : Fin p → ℝ) (B : Fin q → ℝ) (a : Fin p → ℝ) (b : Fin q → ℝ)
    (t : ℝ) : ℝ :=
  (∑ i, t ^ (a i / A i) / (1 - t ^ ((1 : ℝ) / A i))) -
    (∑ j, t ^ (b j / B j) / (1 - t ^ ((1 : ℝ) / B j)))

/-- Karp and Prilepkina, Section Four, printed page Seventeen, Conjecture Three. -/
def wishpool_target_prop : Prop :=
  ∀ (p q : ℕ) (A : Fin p → ℝ) (B : Fin q → ℝ) (a : Fin p → ℝ) (b : Fin q → ℝ),
    0 < p → 0 < q →
    (∀ i, 0 < A i) → (∀ j, 0 < B j) → (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
    0 ≤ FoxHZeroCount.excess a b → FoxHZeroCount.radius A B ≤ 1 →
    (∑ i, A i) = (∑ j, B j) →
    {x : ℝ | x ∈ Set.Ioo 0 (FoxHZeroCount.radius A B) ∧
      FoxHZeroCount.foxH A B a b x = 0}.encard ≤
    {t : ℝ | t ∈ Set.Ioo 0 1 ∧ FoxHZeroCount.control A B a b t = 0}.encard
