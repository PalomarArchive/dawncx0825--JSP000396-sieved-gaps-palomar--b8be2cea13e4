module
public import GapProofs.Strip

@[expose] public section

open Finset Filter Frozen489
open scoped Classical Topology
noncomputable section
namespace Slots
variable {A : Set ℕ}

def B (A : Set ℕ) : ℕ → Prop := (· ∈ sievedSet A)
def starts (A : Set ℕ) (x : ℕ) := range (Nat.count (B A) x)
def atB (A : Set ℕ) := Nat.nth (B A)
def step (A : Set ℕ) (i : ℕ) := atB A (i+1) - atB A i
def far (A : Set ℕ) (H x : ℕ) := (starts A x).filter (fun i => H ≤ step A i)
def cost (A : Set ℕ) (i : ℕ) : ℝ := (step A i : ℝ)^2

theorem proper (hi : (sievedSet A).Infinite) : Proper A := by
  obtain ⟨y,hy⟩ := hi.nonempty
  intro a ha
  obtain ⟨l,h⟩ := ha
  have : a ≠ 1 := fun e => hy.2 _ h (e.symm ▸ one_dvd _)
  omega

theorem monoB (hi : (sievedSet A).Infinite) : StrictMono (atB A) :=
  Nat.nth_strictMono (p:=B A) hi

theorem step_eq (hi : (sievedSet A).Infinite) (i : ℕ) :
    atB A i + step A i = atB A (i+1) :=
  Nat.add_sub_of_le ((monoB hi) i.lt_succ_self).le

theorem void (hi : (sievedSet A).Infinite) (i : ℕ) :
    hole A (atB A i) (step A i) := by
  intro v vl vu
  rw [step_eq hi] at vu
  have vp : 0 < v := by omega
  by_contra! bad
  have mem : B A v := by
    refine ⟨vp,fun a ha d => ?_⟩
    have ap : 0 < a := Nat.pos_of_dvd_of_pos d vp
    exact bad a ⟨ap,ha⟩ d
  exact vl.not_ge (Nat.le_nth_of_lt_nth_succ (p:=B A) vu mem)

theorem separate (hi : (sievedSet A).Infinite) (c : ℝ) (K : ℕ) (s : Finset ℕ) :
    (s : Set ℕ).PairwiseDisjoint (fun i => pairs A c K (atB A i) (step A i)) := by
  have aux (i : ℕ) (p : Pt) (hp : p ∈ pairs A c K (atB A i) (step A i)) :
      atB A i < p.1 ∧ p.1 < atB A (i+1) := by
    have m := mem_Ioo.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hp).1).1).1
    rwa [step_eq hi] at m
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro p hp hq
  rcases lt_or_gt_of_ne ne with l|l
  · exact ((aux i p hp).2.trans_le ((monoB hi).monotone l)).not_ge (aux j p hq).1.le
  · exact ((aux j p hq).2.trans_le ((monoB hi).monotone l)).not_ge (aux i p hp).1.le

theorem tight (hi : (sievedSet A).Infinite) (ht : Thin A) {ε : ℝ} (ep : 0 < ε) :
    ∃ H : ℕ, ∀ᶠ x : ℕ in atTop, (∑ i ∈ far A H x, cost A i) ≤ ε*x := by
  obtain ⟨c,cp,K,kp,gap⟩ := gap_pairs (proper hi) ht
  obtain ⟨L,gp⟩ := eventually_atTop.mp gap
  let t := c^2*ε / (4*K*(8/c+2))
  have tp : 0 < t := by unfold t; positivity
  obtain ⟨n,hsmall⟩ := small ht (Real.sqrt_pos_of_pos tp)
  obtain ⟨H,hH⟩ := exists_nat_gt ((n:ℝ)/c)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (thin_bound ht tp)
  refine ⟨max L H,?_⟩
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0] with x xm xp
  let I := far A (max L H) x
  let P := fun i => pairs A c K (atB A i) (step A i)
  let U := I.biUnion P
  let J := (upto A (2*x)).filter (fun a => n ≤ r A a)
  have jv : Valid A J := fun a ha => (upt.mp (mem_filter.mp ha).1).1
  have hu : (U.card:ℝ) ≤ K * ((8*x/c)*(∑ a ∈ J, wt A a)^2 + (J.card:ℝ)^2) := by
    apply pack_all cp U J jv xp
    intro p hp
    obtain ⟨i,hI,hp⟩ := mem_biUnion.mp hp
    obtain ⟨mem,hg⟩ := mem_filter.mp hI
    have bx : atB A i < x := Nat.nth_lt_of_lt_count (p:=B A) (mem_range.mp mem)
    have gb := (gp _ ((le_max_left _ _).trans hg) _ (void hi i)).1
    have cg : (n:ℝ) ≤ c*step A i := by
      rw [mul_comm]
      exact ((div_lt_iff₀ cp).mp hH).le.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast ((le_max_right _ _).trans hg)) cp.le)
    exact reach cp bx gb cg p hp
  have fj : (J.card:ℝ)^2 ≤ t*(2*x) := by
    have jr : J.card ≤ r A (2*x) := card_filter_le _ _
    have ub := hm (2*x) (by omega)
    push_cast at ub
    exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast jr : (J.card:ℝ) ≤ r A (2*x)) 2).trans ub
  have w : (∑ a ∈ J, wt A a)^2 ≤ t := by
    have u := hsmall J jv fun a ha => (mem_filter.mp ha).2
    exact (pow_le_pow_left₀ (sum_nonneg fun i _ => by unfold wt; positivity) u 2).trans_eq
      (Real.sq_sqrt tp.le)
  have lower : c^2 * (∑ i ∈ I, cost A i) ≤ 4 * (U.card:ℝ) := by
    have dc : U.card = ∑ i ∈ I, (P i).card := card_biUnion (separate hi c K I)
    rw [dc,Nat.cast_sum,mul_sum,mul_sum]
    exact sum_le_sum fun i hI =>
      (gp _ ((le_max_left _ _).trans (mem_filter.mp hI).2) _ (void hi i)).2
  have cu := hu.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left w (show (0:ℝ) ≤ 8*x/c by positivity)) fj) (by positivity))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos cp)
  apply lower.trans
  apply (mul_le_mul_of_nonneg_left cu (show (0:ℝ) ≤ 4 by norm_num)).trans
  have aux : t*(4*K*(8/c+2)) = c^2*ε := div_mul_cancel₀ _ (by positivity)
  linear_combination (x:ℝ) * aux

end Slots
