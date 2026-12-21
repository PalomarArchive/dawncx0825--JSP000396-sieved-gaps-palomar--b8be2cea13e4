module
public import GapProofs.Tail

@[expose] public section

open Finset Filter Frozen489
open scoped Classical Topology
noncomputable section
namespace Slots
variable {A : Set ℕ}

def hit (U : ℕ → Prop) (y k : ℕ) : Prop :=
  U y ∧ 0 < k ∧ U (y+k) ∧ ∀ j, 0 < j → j < k → ¬U (y+j)

def fee (H : ℕ) (U : ℕ → Prop) (y : ℕ) : ℝ :=
  ∑ k ∈ range H, if hit U y k then (k:ℝ)^2 else 0

theorem bounded (H : ℕ) (U : ℕ → Prop) (y : ℕ) :
    0 ≤ fee H U y ∧ fee H U y ≤ (H:ℝ)^3 := by
  constructor
  · exact sum_nonneg (fun k _ => by split <;> positivity)
  apply le_trans (b:=∑ _k ∈ range H, (H:ℝ)^2)
  · apply sum_le_sum
    intro k hk
    split
    · exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (mem_range.mp hk).le) _
    · positivity
  simp [pow_succ, mul_comm]

theorem local_eq {H : ℕ} (U V : ℕ → Prop) (y z : ℕ)
    (h : ∀ j < H+1, U (y+j) ↔ V (z+j)) : fee H U y = fee H V z := by
  apply sum_congr rfl
  intro k hk
  have l := mem_range.mp hk
  have same : hit U y k ↔ hit V z k := by
    unfold hit
    rw [show U y ↔ V z by simpa using h 0 (by omega),h k (by omega)]
    constructor <;> rintro ⟨u,v,w,m⟩ <;> refine ⟨u,v,w,fun j jp jl => ?_⟩
    · exact mt (h j (by omega)).mpr (m j jp jl)
    · exact mt (h j (by omega)).mp (m j jp jl)
  simp only [same]

theorem indexed (hi : (sievedSet A).Infinite) (i k : ℕ) :
    hit (B A) (atB A i) k ↔ k = step A i := by
  have eq := step_eq hi i
  have sg : atB A i < atB A (i+1) := monoB hi i.lt_succ_self
  have ok (n : ℕ) : B A (atB A n) := Nat.nth_mem_of_infinite (p:=B A) hi n
  have lh (j : ℕ) (jp : 0 < j) (jl : j < step A i) : ¬B A (atB A i+j) := by
    intro r
    have hc := Nat.le_nth_of_lt_nth_succ (p:=B A) (k:=i) (by
      change atB A i+j < atB A (i+1); omega) r
    change _ ≤ atB A i at hc
    omega
  constructor
  · rintro ⟨_,pk,hk,z⟩
    rcases lt_trichotomy k (step A i) with l|l|l
    · exact False.elim (lh _ pk l hk)
    · exact l
    · exact False.elim (z _ (by omega) l (eq.symm ▸ ok (i+1)))
  rintro rfl
  exact ⟨ok i, by omega, eq.symm ▸ ok (i+1),lh⟩

theorem split_fee (hi : (sievedSet A).Infinite) (H x : ℕ) :
    GapSumSq A x = (∑ i ∈ far A H x, cost A i) + acc (fee H (B A)) x := by
  have cost_eq (i) : cost A i = ((atB A (i+1):ℝ) - atB A i)^2 := by
    unfold cost step
    rw [Nat.cast_sub ((monoB hi) (Nat.lt_succ_self i)).le]
  have full : GapSumSq A x = ∑ i ∈ starts A x, cost A i := by
    simp_rw [cost_eq]
    simp only [GapSumSq]
    rw [Nat.Iio_eq_range]
    rfl
  rw [full, ← sum_filter_add_sum_filter_not (starts A x) (fun i => H ≤ step A i) (cost A)]
  congr 1
  have zero : ∑ y ∈ (range x).filter (B A), fee H (B A) y = acc (fee H (B A)) x := by
    apply sum_filter_of_ne
    intro y _ ne
    by_contra hn
    apply ne
    exact sum_eq_zero fun k _ => ite_eq_right (fun l => hn l.1)
  rw [← zero, sum_filter]
  apply sum_bij (fun i _ => atB A i)
  · intro i hi'
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.nth_lt_of_lt_count (p:=B A) (mem_range.mp hi')),
      Nat.nth_mem_of_infinite (p:=B A) hi i⟩
  · exact fun i _ j _ h => (monoB hi).injective h
  · intro y hy
    obtain ⟨l,w⟩ := mem_filter.mp hy
    exact ⟨Nat.count (B A) y,mem_range.mpr (Nat.count_strict_mono w (mem_range.mp l)),Nat.nth_count w⟩
  intro i _
  unfold fee
  simp_rw [indexed hi]
  simp [cost, mem_range]

end Slots
