module
public import Mathlib.Data.Nat.Nth
public import Mathlib.Analysis.PSeriesComplex

@[expose] public section


/- Challenge specification adapted from Formal Conjectures, Erdős #489.
Copyright 2026 The Formal Conjectures Authors. Apache-2.0. -/
namespace Frozen489
open Filter
open scoped Topology Classical
noncomputable section

def sievedSet (A : Set ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∀ a ∈ A, ¬a ∣ n}

def GapSumSq (A : Set ℕ) (x : ℕ) : ℝ :=
  let B := sievedSet A
  let b := Nat.nth (· ∈ B)
  ∑ i < Nat.count (· ∈ B) x, ((b (i+1) : ℝ) - b i) ^ 2

def erdos_489 : Prop :=
  ∀ (A : Set ℕ),
    (fun x : ℕ => (((Finset.Icc 1 x).filter (· ∈ A)).card : ℝ)) =o[atTop]
      (fun x : ℕ => (x : ℝ).sqrt) →
    (sievedSet A).Infinite →
    ∃ L : ℝ, Tendsto (fun x : ℕ => GapSumSq A x / (x : ℝ)) atTop (𝓝 L)

end
end Frozen489
