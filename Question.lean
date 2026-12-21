module
public import Mathlib.Data.Nat.Nth
public import Mathlib.Analysis.PSeriesComplex

@[expose] public section

/- Type comparison only. Derived from the Formal Conjectures Authors'
   Erdős problem 489 under Apache-2.0. SHA-256 of the input statement file
   78af6e65d6021eb41c90aeef69e4af61fc46adee694fcd3d7b0854dd61a507a3 -/
namespace StatementReview
open Filter
open scoped Topology
open scoped Classical
def sievedSet (A : Set ℕ) : Set ℕ := {n : ℕ | 0 < n ∧ ∀ a ∈ A, ¬(a ∣ n)}

noncomputable def GapSumSq (A : Set ℕ) (x : ℕ) : ℝ :=
  open scoped Classical in
  letI B := sievedSet A
  let b := Nat.nth (· ∈ B)
  ∑ i < Nat.count (· ∈ B) x, ((b (i + 1) : ℝ) - b i) ^ 2

/-- Erdős 489. For a thin divisor sieve with infinitely many survivors, the sum of the squared gaps divided by the cutoff has a finite limit. -/
theorem solve489 : ∀ (A : Set ℕ),
      (fun x : ℕ => (((Finset.Icc 1 x).filter (· ∈ A)).card : ℝ)) =o[atTop]
        (fun x : ℕ => (x : ℝ).sqrt) →
      (sievedSet A).Infinite →
      ∃ L : ℝ, Tendsto (fun x : ℕ => GapSumSq A x / (x : ℝ)) atTop (𝓝 L) :=
  by sorry
end StatementReview
