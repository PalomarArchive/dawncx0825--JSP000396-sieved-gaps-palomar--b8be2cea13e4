module
public import GapProofs.Windows

@[expose] public section

open Finset Filter Frozen489
open scoped Classical Topology
noncomputable section
namespace Slots
variable {A : Set ℕ}

def mism (A : Set ℕ) (s : Finset ℕ) (Z : ℕ) :=
  (range Z).filter (fun i => ¬(B A i ↔ avoid s i))

theorem difference (ht : Thin A) {t : ℝ} (tp : 0 < t) :
    ∃ s : Finset ℕ, Valid A s ∧ ∀ Z : ℕ, ((mism A s Z).card:ℝ) ≤ 1 + Z*t := by
  obtain ⟨n,hn⟩ := small ht tp
  obtain ⟨s,hs⟩ := takeRanks A n
  have vs : Valid A s := fun a ha => ((hs _).mp ha).1
  refine ⟨s,vs,fun Z => ?_⟩
  let J := upto A Z \ s
  let D := fun a => (Icc 1 Z).filter (a ∣ ·)
  have vj : Valid A J := fun i hi => (upt.mp (mem_sdiff.mp hi).1).1
  have tail := hn J vj (fun a ha => le_of_not_gt fun l =>
    (mem_sdiff.mp ha).2 ((hs _).mpr ⟨vj a ha,l⟩))
  have cover0 : mism A s Z ⊆ insert 0 (J.biUnion D) := by
    intro i hi
    obtain ⟨iz,m⟩ := mem_filter.mp hi
    by_cases ip : i = 0
    · exact mem_insert.mpr (.inl ip)
    have ii := Nat.pos_of_ne_zero ip
    have up := (mem_range.mp iz).le
    have fwd : B A i → avoid s i := fun b a h => b.2 a (vs a h).2
    have pr : avoid s i := by by_contra no; exact m ⟨fwd,fun h => (no h).elim⟩
    have bad : ¬∀ a ∈ A, ¬a ∣ i := fun hv => m ⟨fwd,fun _ => ⟨ii,hv⟩⟩
    push Not at bad
    obtain ⟨a,h,d⟩ := bad
    have ma : a ∈ M A := ⟨Nat.pos_of_dvd_of_pos d ii,h⟩
    have au := (Nat.le_of_dvd ii d).trans up
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨upt.mpr ⟨ma,au⟩,fun l => pr a l d⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨ii,up⟩,d⟩⟩)
  have cs : ∀ i ∈ J, ((D i).card:ℝ) ≤ Z*wt A i := by
    intro i hi
    have ip := (vj i hi).1
    have c : (D i).card ≤ (Icc 1 (Z/i)).card := by
      apply card_le_card_of_injOn (fun a => a/i)
      · intro a ha
        obtain ⟨l,d⟩ := mem_filter.mp ha
        obtain ⟨u,v⟩ := mem_Icc.mp l
        exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le ip).mpr
          (by simpa using Nat.le_of_dvd u d),Nat.div_le_div_right v⟩
      intro a ha b hb eq
      exact (Nat.div_mul_cancel (mem_filter.mp ha).2).symm.trans
        ((congrArg (· * i) eq).trans (Nat.div_mul_cancel (mem_filter.mp hb).2))
    simp only [Nat.card_Icc,Nat.add_sub_cancel] at c
    apply le_trans _ (mul_le_mul_of_nonneg_left (one_wt (vj i hi)) (Nat.cast_nonneg _))
    rw [mul_one_div,le_div_iff₀ (by exact_mod_cast ip)]
    exact_mod_cast ((Nat.le_div_iff_mul_le ip).mp c)
  have r := (cover _ J D (fun i hi => mem_biUnion.mp hi)).trans (sum_le_sum cs)
  rw [← mul_sum] at r
  have cu : ((mism A s Z).card:ℝ) ≤ ((J.biUnion D).card:ℝ)+1 := by
    exact_mod_cast (card_le_card cover0).trans (card_insert_le _ _)
  linarith [mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg (α:=ℝ) Z)]

theorem local_error (H x : ℕ) (s : Finset ℕ) :
    |acc (fee H (B A)) x - acc (fee H (avoid s)) x| ≤
      ((mism A s (x+H)).card:ℝ) * (H+1:ℝ)*(H:ℝ)^3 := by
  let E k := (range x).filter (fun y => y+k ∈ mism A s (x+H))
  let F n := fee H (B A) n - fee H (avoid s) n
  let V := (range x).filter (fun n => F n ≠ 0)
  have v : (V.card:ℝ) ≤ ∑ _ ∈ range (H+1), ((mism A s (x+H)).card:ℝ) := by
    apply le_trans (b:=∑ k ∈ range (H+1), ((E k).card:ℝ))
    · apply cover
      intro y hy
      obtain ⟨yx,err⟩ := mem_filter.mp hy
      by_contra! hn
      apply err
      apply sub_eq_zero.mpr
      apply local_eq
      intro k hk
      by_contra bad
      have l := mem_range.mp yx
      exact hn k (mem_range.mpr hk) (mem_filter.mpr ⟨yx,mem_filter.mpr ⟨mem_range.mpr (by omega),bad⟩⟩)
    apply sum_le_sum
    intro k _
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun y => y+k)
    · exact fun i hi => (mem_filter.mp hi).2
    exact fun _ _ _ _ h => Nat.add_right_cancel h
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at v
  unfold acc
  rw [← sum_sub_distrib]
  change |∑ i ∈ range x, F i| ≤ _
  rw [← sum_filter_of_ne (p:=fun i => F i ≠ 0) (fun i _ h => h)]
  apply (abs_sum_le_sum_abs _ V).trans
  apply le_trans (b:=∑ _i ∈ V, (H:ℝ)^3)
  · apply sum_le_sum
    intro i _
    have u := bounded H (B A) i
    have w := bounded H (avoid s) i
    unfold F
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [sum_const,nsmul_eq_mul]
  rw [mul_comm (↑(mism A s (x+H)).card : ℝ) _]
  exact mul_le_mul_of_nonneg_right v (by positivity)

theorem nearby (ht : Thin A) (H : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ l : ℝ, ∀ᶠ x : ℕ in atTop, |acc (fee H (B A)) x / x - l| < ε := by
  let D := ((H:ℝ)+1)*(H:ℝ)^3
  let t := ε/(8*(D+1))
  have dp : 0 ≤ D := by unfold D; positivity
  have tp : 0 < t := by unfold t; positivity
  obtain ⟨s,vs,u⟩ := difference ht tp
  have pp : 0 < period s := prod_pos fun i hi => (vs i hi).1
  have per := periodic_mean pp (fee H (avoid s)) (fun i => local_eq _ _ _ _ (fun j _ => by
    rw [add_right_comm]; apply one_period))
  obtain ⟨N,hN⟩ := exists_nat_gt (1/t)
  refine ⟨acc (fee H (avoid s)) (period s) / ↑(period s),?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp per) (ε/2) (by positivity),eventually_ge_atTop H,
    eventually_ge_atTop N,eventually_gt_atTop 0] with x hx h1 h2 h3
  rw [Real.dist_eq] at hx
  have l : 1 < (x:ℝ)*t := (div_lt_iff₀ tp).mp (hN.trans_le (by exact_mod_cast h2))
  have r := u (x+H)
  rw [Nat.cast_add] at r
  have z : ((mism A s (x+H)).card:ℝ) ≤ 3*x*t := by
    linarith [mul_le_mul_of_nonneg_right (show (H:ℝ) ≤ x by exact_mod_cast h1) tp.le]
  have bound : |acc (fee H (B A)) x / x - acc (fee H (avoid s)) x / x| ≤ ε/2 := by
    rw [← sub_div,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ x),div_le_iff₀ (by positivity)]
    apply (local_error H x s).trans
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_right z dp).trans
    have et : t*(8*(D+1)) = ε := div_mul_cancel₀ _ (by positivity)
    have b : 3*t*D ≤ ε/2 := by linarith [mul_nonneg tp.le dp]
    linarith [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) x)]
  rw [abs_lt] at hx ⊢
  rw [abs_le] at bound
  constructor <;> linarith
end Slots
