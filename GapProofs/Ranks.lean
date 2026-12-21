module
public import GapProofs.Packing

@[expose] public section


open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Slots
def upto (A : Set ℕ) (x : ℕ) := (Icc 1 x).filter (· ∈ A)
def r (A : Set ℕ) (x : ℕ) : ℕ := (upto A x).card
def Thin (A : Set ℕ) := (fun x => (r A x:ℝ)) =o[atTop] (fun x => Real.sqrt (x:ℝ))
def M (A : Set ℕ) := {a | 0 < a ∧ a ∈ A}
def Valid (A : Set ℕ) (s : Finset ℕ) := ∀ a ∈ s, a ∈ M A
def wt (A : Set ℕ) (a : ℕ) : ℝ := Real.sqrt (r A a) / a

variable {A : Set ℕ} {a b : ℕ}
theorem upt : a ∈ upto A b ↔ a ∈ M A ∧ a ≤ b := by
  simp [upto,M,and_left_comm,and_comm,Nat.succ_le_iff]
theorem rm (A : Set ℕ) : Monotone (r A) := by
  intro a b h
  exact card_le_card (fun x hx => upt.mpr ⟨(upt.mp hx).1,(upt.mp hx).2.trans h⟩)
theorem rle (A : Set ℕ) (a : ℕ) : r A a ≤ a :=
  (card_filter_le _ _).trans (by simp)
theorem rp (h : a ∈ M A) : 0 < r A a := card_pos.mpr ⟨a,upt.mpr ⟨h,le_rfl⟩⟩
theorem rise (hb : b ∈ M A) (h : a < b) : r A a < r A b := by
  apply card_lt_card
  refine ⟨fun x hx => upt.mpr ⟨(upt.mp hx).1,(upt.mp hx).2.trans h.le⟩,?_⟩
  exact fun k => h.not_ge (upt.mp (k (upt.mpr ⟨hb,le_rfl⟩))).2
theorem ri (A : Set ℕ) : Set.InjOn (r A) (M A) := by
  intro a ha b hb he
  rcases lt_trichotomy a b with l|l|l
  · exact False.elim ((rise hb l).ne he)
  · exact l
  · exact False.elim ((rise ha l).ne he.symm)
theorem rcard {s : Finset ℕ} (vs : Valid A s) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ a ∈ s, (r A a:ℝ) < c) : (s.card:ℝ) ≤ c := by
  have h : s.card ≤ (Icc 1 ⌊c⌋₊).card := by
    apply card_le_card_of_injOn (r A)
    · exact fun x hx => mem_Icc.mpr ⟨rp (vs x hx),Nat.le_floor (bound x hx).le⟩
    exact fun x hx y hy => ri A (vs x hx) (vs y hy)
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hc)
theorem takeRanks (A : Set ℕ) (n : ℕ) : ∃ s : Finset ℕ, ∀ a, a ∈ s ↔ a ∈ M A ∧ r A a < n := by
  let U := {a | a ∈ M A ∧ r A a < n}
  have uf : U.Finite := by
    apply Set.Finite.of_finite_image _ ((ri A).mono (show U ⊆ M A from fun a ha => ha.1))
    apply (finite_toSet (range n)).subset
    rintro _ ⟨x,h,rfl⟩
    exact mem_range.mpr h.2
  exact ⟨uf.toFinset,fun a => uf.mem_toFinset⟩

theorem thin_bound (ht : Thin A) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℕ in atTop, (r A x:ℝ) ^ 2 ≤ c * x := by
  have b := Asymptotics.IsLittleO.bound ht (Real.sqrt_pos_of_pos hc)
  filter_upwards [b] with x hx
  simp only [Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg (Real.sqrt_nonneg _)] at hx
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hx 2
  rwa [mul_pow, Real.sq_sqrt hc.le,Real.sq_sqrt (Nat.cast_nonneg _)] at h

theorem finite_tail {f : ℕ → ℝ} (hf : Summable f) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, ∀ s : Finset ℕ, (∀ a ∈ s, n ≤ a) → ∑ a ∈ s, f a ≤ ε := by
  obtain ⟨t,ht⟩ := summable_iff_vanishing_norm.mp hf ε he
  refine ⟨t.sup id + 1,fun s hs => (le_abs_self _).trans (ht s ?_).le⟩
  exact disjoint_left.mpr fun a ha hb => (not_lt.mpr (le_sup (f:=id) hb)) (hs a ha)

theorem one_wt (h : a ∈ M A) : 1 / (a:ℝ) ≤ wt A a := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Real.one_le_sqrt.mpr (by exact_mod_cast (rp h : 1 ≤ r A a))

theorem small (ht : Thin A) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, ∀ s : Finset ℕ, Valid A s → (∀ a ∈ s, n ≤ r A a) → ∑ a ∈ s, wt A a ≤ ε := by
  obtain ⟨m,hm⟩ := finite_tail (Real.summable_one_div_nat_rpow.mpr (show (1:ℝ)<3/2 by norm_num)) he
  obtain ⟨k,hk⟩ := eventually_atTop.mp (thin_bound ht zero_lt_one)
  refine ⟨max k m,fun s hs hr => ?_⟩
  have b := hm (s.image (r A)) (by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact (le_max_right _ _).trans (hr a ha))
  rw [sum_image (show Set.InjOn (r A) ↑s from fun a ha b hb => ri A (hs a ha) (hs b hb))] at b
  apply le_trans _ b
  apply sum_le_sum
  intro i hi
  have pos : (0:ℝ) < r A i := by exact_mod_cast rp (hs i hi)
  have bnd := hk i (((le_max_left _ _).trans (hr i hi)).trans (rle A i))
  rw [one_mul] at bnd
  unfold wt
  rw [Real.sqrt_eq_rpow, div_le_div_iff₀ (by exact_mod_cast (hs i hi).1) (by positivity),
    ← Real.rpow_add pos, show (1:ℝ)/2+3/2 = ↑(2:ℕ) by norm_num, Real.rpow_natCast, one_mul]
  exact bnd
end Slots
