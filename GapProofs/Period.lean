module
public import GapProofs.Ranks

@[expose] public section

open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Slots

def acc (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, f i

theorem blocks {P : ℕ} {f : ℕ → ℝ} (h : ∀ i, f (i+P) = f i) (q n : ℕ) :
    acc f (n + P*q) = acc f n + q * acc f P := by
  have single (j : ℕ) : acc f (j+P) = acc f j + acc f P := by
    induction j with
    | zero => simp [acc]
    | succ j ih =>
      rw [Nat.succ_add, show ∀ a, acc f (a+1) = acc f a + f a from sum_range_succ f, h, ih]
      unfold acc
      rw [sum_range_succ]; ring
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← add_assoc, single, ih, Nat.cast_succ]; ring

theorem periodic_mean {P : ℕ} (hp : 0 < P) (f : ℕ → ℝ) (h : ∀ i, f (i+P) = f i) :
    Tendsto (fun x : ℕ => acc f x / x) atTop (𝓝 (acc f P / P)) := by
  let c := acc f P / P
  let e (i : ℕ) := |acc f i - i*c|
  let C := ∑ i ∈ range P, e i
  have z : Tendsto (fun x : ℕ => C / (x:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [z.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with x hx xp
  have rp : 0 < (P:ℝ) := by exact_mod_cast hp
  have xx : 0 < (x:ℝ) := by exact_mod_cast xp
  have ee : e x ≤ C := by
    have t := blocks h (x/P) (x%P)
    rw [Nat.mod_add_div] at t
    have v : e x = e (x%P) := by
      unfold e
      rw [t]
      congr 1
      have cast := congrArg (fun n : ℕ => (n:ℝ)) (Nat.mod_add_div x P)
      push_cast at cast
      unfold c
      field_simp
      linear_combination (acc f P) * cast
    rw [v]
    exact single_le_sum (f:=e) (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.mod_lt _ hp))
  rw [Real.dist_eq]
  change |acc f x / x - c| < ε
  rw [div_sub' xx.ne', abs_div,abs_of_pos xx]
  exact (div_le_div_of_nonneg_right ee xx.le).trans_lt hx

def avoid (s : Finset ℕ) (n : ℕ) := ∀ a ∈ s, ¬ a ∣ n
def period (s : Finset ℕ) := ∏ a ∈ s, a
def delta (s : Finset ℕ) : ℝ := ∏ a ∈ s, (1 - 1 / (a:ℝ))
def one (s : Finset ℕ) (n : ℕ) : ℝ := if avoid s n then 1 else 0
theorem one_period (s : Finset ℕ) (n : ℕ) : avoid s (n+period s) ↔ avoid s n := by
  unfold avoid
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  exact not_congr (Nat.dvd_add_iff_left (dvd_prod_of_mem id ha)).symm

theorem count_avoid (s : Finset ℕ) (x : ℕ) :
    acc (one s) x = (((range x).filter (avoid s)).card:ℝ) := by
  simp [acc, one]

theorem factors (s : Finset ℕ) (hs : ∀ a ∈ s, 2 ≤ a) :
    (period s:ℝ) * delta s ≤ acc (one s) (period s) := by
  induction s using Finset.induction_on with
  | empty => simp [period, delta, acc, one, avoid]
  | @insert a s ha ih =>
    have ha2 := hs a (mem_insert_self _ _)
    have ap : 0 < a := by omega
    have ar : (0:ℝ) < a := by positivity
    have hS := ih (fun k hk => hs k (mem_insert_of_mem hk))
    have pe : period (insert a s) = period s * a := by simp [period,prod_insert ha,mul_comm]
    have de : delta (insert a s) = (1-1/(a:ℝ))*delta s := prod_insert ha
    let q := period s * a
    let old := (range q).filter (avoid s)
    have lost : (old.filter (fun i => a ∣ i)).card ≤ ((range (period s)).filter (avoid s)).card := by
      apply card_le_card_of_injOn (fun i => i/a)
      · intro i hi
        obtain ⟨hi,d⟩ := mem_filter.mp hi
        obtain ⟨l,v⟩ := mem_filter.mp hi
        refine mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul ap).mpr (mem_range.mp l)),?_⟩
        intro k hk kd
        apply v k hk
        rw [← Nat.div_mul_cancel d]
        exact dvd_mul_of_dvd_left kd _
      intro i hi j hj he
      exact (Nat.div_mul_cancel (mem_filter.mp hi).2).symm.trans
        ((congrArg (· * a) he).trans (Nat.div_mul_cancel (mem_filter.mp hj).2))
    have good : old.filter (fun i => ¬ a ∣ i) = (range q).filter (avoid (insert a s)) := by
      ext; simp [old,avoid,and_comm,and_left_comm]
    have cnt := card_filter_add_card_filter_not (s:=old) (fun i => a ∣ i)
    rw [good] at cnt
    have hq := blocks (P:=period s) (f:=one s) (by simp [one,one_period]) a 0
    simp only [zero_add,show acc (one s) 0 = 0 by simp [acc]] at hq
    rw [count_avoid] at hq
    have hc : (a:ℝ)-1 ≥ 0 := sub_nonneg.mpr (by exact_mod_cast ap)
    have mul := mul_le_mul_of_nonneg_left hS hc
    rw [pe,de, Nat.cast_mul, count_avoid,
      show (period s:ℝ)*a*((1-1/(a:ℝ))*delta s) = ((a:ℝ)-1)*((period s:ℝ)*delta s) by field_simp]
    apply mul.trans
    rw [sub_mul,one_mul,← hq,count_avoid]
    change (old.card:ℝ) - _ ≤ (((range q).filter (avoid (insert a s))).card : ℝ)
    rw [sub_le_iff_le_add]
    exact_mod_cast (by omega : old.card ≤ ((range q).filter (avoid (insert a s))).card +
      ((range (period s)).filter (avoid s)).card)

variable {A : Set ℕ}
def Proper (A : Set ℕ) := ∀ a ∈ M A, 2 ≤ a

theorem dpos (P : Proper A) {s : Finset ℕ} (h : Valid A s) : 0 < delta s := by
  apply prod_pos
  intro a ha
  have : (1:ℝ) < a := by exact_mod_cast (P a (h a ha) : 1 < a)
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr this)

theorem dlower (P : Proper A) {s : Finset ℕ} (h : Valid A s) :
    1 - (∑ i ∈ s, 1 / (i:ℝ)) ≤ delta s := by
  induction s using Finset.induction_on with
  | empty => simp [delta]
  | @insert a s ha ih =>
    have h' : Valid A s := fun k hk => h k (mem_insert_of_mem hk)
    have ha' : 0 < 1 - 1 / (a:ℝ) := by
      have ap : (1:ℝ) < a := by exact_mod_cast (P a (h a (mem_insert_self a s)) : 1 < a)
      exact sub_pos.mpr ((div_lt_one (by linarith)).mpr ap)
    rw [sum_insert ha,show delta (insert a s) = (1-1/(a:ℝ))*delta s from prod_insert ha]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih h') ha'.le)
    nlinarith [show 0 ≤ (1/(a:ℝ)) * (∑ i ∈ s, 1 / (i:ℝ)) by exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)]

theorem density (P : Proper A) (ht : Thin A) :
    ∃ c : ℝ, 0 < c ∧ ∃ s, Valid A s ∧ 16*c ≤ delta s ∧
    ∀ t : Finset ℕ, Valid A t → Disjoint t s → ∑ i ∈ t, 1 / (i:ℝ) ≤ c := by
  obtain ⟨m,hm⟩ := small ht (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨v,hv⟩ := takeRanks A m
  have vv : Valid A v := fun i hi => ((hv _).mp hi).1
  let c := delta v / 32
  have cp : 0 < c := div_pos (dpos P vv) (by norm_num)
  obtain ⟨n,hn⟩ := small ht cp
  obtain ⟨s,hs⟩ := takeRanks A (max m n)
  have vs : Valid A s := fun i hi => ((hs _).mp hi).1
  have sub : v ⊆ s := fun i hi => (hs _).mpr ⟨vv _ hi,(((hv _).mp hi).2).trans_le (le_max_left _ _)⟩
  refine ⟨c,cp,s,vs,?_,?_⟩
  · have vt : Valid A (s \ v) := fun i hi => vs i (mem_sdiff.mp hi).1
    have tail := hm _ vt (by
      intro i hi
      exact le_of_not_gt fun l => (mem_sdiff.mp hi).2 ((hv _).mpr ⟨vt i hi,l⟩))
    have d := dlower P vt
    have t' := (sum_le_sum (fun i hi => one_wt (vt i hi))).trans tail
    have d' : 1/2 ≤ delta (s \ v) := by linarith
    rw [show delta s = delta (s \ v) * delta v from (prod_sdiff sub).symm]
    exact le_trans (by unfold c; linarith) (mul_le_mul_of_nonneg_right d' (dpos P vv).le)
  intro t vt dis
  apply (sum_le_sum (fun i hi => one_wt (vt i hi))).trans
  exact hn t vt fun i hi => le_of_not_gt fun l =>
    disjoint_left.mp dis hi ((hs _).mpr ⟨vt i hi,l.trans_le (le_max_right _ _)⟩)

theorem local_mass (P : Proper A) {s : Finset ℕ} (vs : Valid A s) {b g : ℕ}
    (hg : 2*period s ≤ g) :
    (g:ℝ) * delta s ≤ 2 * (((Ico b (b+g)).filter (avoid s)).card:ℝ) := by
  let q := g/period s
  have pp : 0 < period s := prod_pos fun i hi => (vs i hi).1
  have hi : period s * q ≤ g := Nat.mul_div_le _ _
  have lo : g ≤ 2*(q*period s) := by
    have d := Nat.mod_add_div g (period s)
    have u := Nat.mod_lt g pp
    rw [mul_comm q]
    unfold q; omega
  have inter : (((Ico b (b + period s*q)).filter (avoid s)).card:ℝ) =
      q * acc (one s) (period s) := by
    have t := blocks (P:=period s) (f:=one s) (by simp [one,one_period]) q b
    have v := sum_Ico_eq_sub (one s) (Nat.le_add_right b (period s*q))
    unfold acc at t ⊢
    rw [t,add_sub_cancel_left] at v
    simpa [one] using v
  have sub : (Ico b (b+period s*q)).filter (avoid s) ⊆ (Ico b (b+g)).filter (avoid s) :=
    filter_subset_filter _ (Ico_subset_Ico_right (by omega))
  have cu := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card sub)
  rw [inter] at cu
  have low : (g:ℝ) ≤ 2*(q*(period s:ℝ)) := by exact_mod_cast lo
  have z := mul_le_mul_of_nonneg_right low (dpos P vs).le
  have w := mul_le_mul_of_nonneg_left (factors s (fun i hi => P i (vs i hi))) (Nat.cast_nonneg (α:=ℝ) q)
  linarith

end Slots
