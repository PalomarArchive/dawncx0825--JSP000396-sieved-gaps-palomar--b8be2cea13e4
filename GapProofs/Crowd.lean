module
public import GapProofs.Period

@[expose] public section

open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Slots
variable {A : Set ℕ}

def hole (A : Set ℕ) (b g : ℕ) := ∀ v, b < v → v < b+g → ∃ a ∈ M A, a ∣ v
def big (A : Set ℕ) (c : ℝ) (g v : ℕ) := ∃ a ∈ M A, a ∣ v ∧ c*g ≤ (r A a:ℝ)

theorem candidates (P : Proper A) (ht : Thin A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ g : ℕ in atTop, ∀ b : ℕ, hole A b g →
      ∃ T : Finset ℕ, c*g ≤ (T.card:ℝ) ∧ ∀ v ∈ T, b < v ∧ v < b+g ∧ big A c g v := by
  obtain ⟨c,cp,s,vs,hc,tail⟩ := density P ht
  obtain ⟨L,hL⟩ := exists_nat_gt (1/c)
  refine ⟨c,cp,?_⟩
  filter_upwards [eventually_ge_atTop (2*period s),eventually_ge_atTop L] with g g0 g1
  intro b he
  let U := (Ico b (b+g)).filter (avoid s)
  let T := U.filter (fun v => b < v ∧ big A c g v)
  let J := ((upto A (b+g) \ s).filter fun a => (r A a:ℝ) < c*g)
  let B (a : ℕ) := U.filter (a ∣ ·)
  have vj : Valid A J := fun a ha => (upt.mp (mem_sdiff.mp (mem_filter.mp ha).1).1).1
  have um (v) (hv : v ∈ U) := mem_Ico.mp (mem_filter.mp hv).1
  have sub : U ⊆ insert b (T ∪ J.biUnion B) := by
    intro v hv
    rcases (um v hv).1.eq_or_lt with eq|lt
    · exact mem_insert.mpr (Or.inl eq.symm)
    apply mem_insert_of_mem
    by_cases h : big A c g v
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,lt,h⟩)
    obtain ⟨a,ha,d⟩ := he v lt (um v hv).2
    have ad := Nat.le_of_dvd (by omega : 0 < v) d
    apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨a,mem_filter.mpr ⟨mem_sdiff.mpr ⟨upt.mpr ⟨ha,ad.trans (um v hv).2.le⟩,?_⟩,?_⟩,
      mem_filter.mpr ⟨hv,d⟩⟩
    · exact fun ha' => (mem_filter.mp hv).2 a ha' d
    · exact lt_of_not_ge (fun l => h ⟨a,ha,d,l⟩)
  have bc : ((J.biUnion B).card:ℝ) ≤ ∑ i ∈ J, ((g:ℝ)*(1/(i:ℝ))+1) := by
    apply (cover _ J B (fun x hx => mem_biUnion.mp hx)).trans
    apply sum_le_sum
    intro a ha
    rw [mul_one_div]
    apply many (vj a ha).1
    intro u hu
    obtain ⟨uu,d⟩ := mem_filter.mp hu
    exact ⟨(um u uu).1,(um u uu).2.le,d⟩
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at bc
  have jc := rcard vj (show 0 ≤ c*g by positivity) (fun i hi => (mem_filter.mp hi).2)
  have tb := tail J vj (disjoint_left.mpr fun i hi => (mem_sdiff.mp (mem_filter.mp hi).1).2)
  have cc := (card_le_card sub).trans (card_insert_le _ _)
  have ui : (U.card:ℝ) ≤ T.card + ((J.biUnion B).card:ℝ) + 1 := by
    exact_mod_cast cc.trans (Nat.add_le_add_right (card_union_le _ _) _)
  have m := local_mass (b:=b) P vs g0
  change (g:ℝ) * delta s ≤ 2*(U.card:ℝ) at m
  have lo : 1 < (g:ℝ)*c := (div_lt_iff₀ cp).mp (hL.trans_le (by exact_mod_cast g1))
  refine ⟨T,?_,fun v hv => ⟨(mem_filter.mp hv).2.1,(um v (mem_filter.mp hv).1).2,
      (mem_filter.mp hv).2.2⟩⟩
  linarith [mul_le_mul_of_nonneg_left tb (Nat.cast_nonneg (α:=ℝ) g),
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) g)]

def good (K : ℕ) (T : Finset ℕ) := (T ×ˢ T).filter (fun p => p.1 < p.2 ∧ Nat.gcd p.1 p.2 < K)

theorem crowd {c : ℝ} (cp : 0 < c) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ g : ℕ in atTop, ∀ b : ℕ, ∀ T : Finset ℕ, T ⊆ Ico b (b+g) →
      c*g ≤ (T.card:ℝ) → c^2 * (g:ℝ)^2 ≤ 4 * ((good K T).card:ℝ) := by
  obtain ⟨k,hk⟩ := finite_tail (Real.summable_one_div_nat_rpow.mpr (show (1:ℝ)<↑(2:ℕ) by norm_num))
    (show 0 < c^2 / 16 by positivity)
  let K := k+1
  obtain ⟨N,hN⟩ := exists_nat_gt (4/c^2)
  refine ⟨K,Nat.succ_pos _,?_⟩
  filter_upwards [eventually_ge_atTop N] with g hg
  intro b T sub card
  let J := Icc K g
  let R (i : ℕ) := T.filter (i ∣ ·)
  let bad := J.biUnion (fun i => R i ×ˢ R i)
  have rc (i) (hi : i ∈ J) : ((R i ×ˢ R i).card:ℝ) ≤
      (4*(g:ℝ)^2)*(1/(i:ℝ)^(↑(2:ℕ):ℝ)) := by
    have ip : 0 < i := (Nat.succ_pos k).trans_le (mem_Icc.mp hi).1
    have r1 : ((R i).card:ℝ) ≤ (g:ℝ)/i + 1 := by
      apply many (b:=b) ip
      intro n hn
      obtain ⟨n1,n2⟩ := mem_filter.mp hn
      obtain ⟨l,u⟩ := mem_Ico.mp (sub n1)
      exact ⟨l,u.le,n2⟩
    have l : (1:ℝ) ≤ (g:ℝ)/i := (one_le_div (by positivity)).mpr (by exact_mod_cast (mem_Icc.mp hi).2)
    rw [card_product,Nat.cast_mul,Real.rpow_natCast,← sq]
    apply le_trans (pow_le_pow_left₀ (by positivity) (show ((R i).card:ℝ) ≤ 2*((g:ℝ)/i) by linarith) 2)
    field_simp
    norm_num; exact le_of_eq (mul_comm _ _)
  have bound : (bad.card:ℝ) ≤ (4*(g:ℝ)^2)*(c^2/16) := by
    apply (cover bad J (fun i => R i ×ˢ R i) (fun x hx => mem_biUnion.mp hx)).trans
    apply (sum_le_sum rc).trans
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hk J (fun i hi => (Nat.le_succ k).trans (mem_Icc.mp hi).1)
  let G := good K T
  let V := T ×ˢ T
  have subs : V ⊆ ((G ∪ G.image Prod.swap) ∪ T.image (fun i => (i,i))) ∪ bad := by
    rintro ⟨n,m⟩ hv
    obtain ⟨hn,hm⟩ := mem_product.mp hv
    by_cases he : n=m
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨n,hn,by simp [he]⟩))
    by_cases gl : Nat.gcd n m < K
    · apply mem_union_left; apply mem_union_left
      rcases lt_or_gt_of_ne he with l|l
      · exact mem_union_left _ (mem_filter.mpr ⟨hv,l,gl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨(m,n),mem_filter.mpr
          ⟨mem_product.mpr ⟨hm,hn⟩,l,by simpa [Nat.gcd_comm] using gl⟩,rfl⟩)
    apply mem_union_right
    have h1 := mem_Ico.mp (sub hn)
    have h2 := mem_Ico.mp (sub hm)
    have div1 := Nat.gcd_dvd_left n m
    have div2 := Nat.gcd_dvd_right n m
    have small : Nat.gcd n m ≤ g := by
      rcases lt_or_gt_of_ne he with l|l
      · exact (Nat.le_of_dvd (by omega : 0<m-n) (Nat.dvd_sub div2 div1)).trans (by omega)
      · exact (Nat.le_of_dvd (by omega : 0<n-m) (Nat.dvd_sub div1 div2)).trans (by omega)
    exact mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨le_of_not_gt gl,small⟩,mem_product.mpr
      ⟨mem_filter.mpr ⟨hn,div1⟩,mem_filter.mpr ⟨hm,div2⟩⟩⟩
  have cn : (T.card:ℝ)^2 ≤ G.card + (G.card:ℝ) + g + bad.card := by
    have size : T.card ≤ g := (card_le_card sub).trans (by simp)
    rw [sq]
    exact_mod_cast (show T.card * T.card ≤ G.card + G.card + g + bad.card by
      rw [← card_product]
      exact (card_le_card subs).trans ((card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add
          ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) (card_image_le.trans size))) _)))
  have l : 4 < (g:ℝ)*c^2 := (div_lt_iff₀ (by positivity)).mp (hN.trans_le (by exact_mod_cast hg))
  change c^2 * (g:ℝ)^2 ≤ 4 * (G.card:ℝ)
  linarith [mul_le_mul_of_nonneg_left l.le (Nat.cast_nonneg (α:=ℝ) g),
    pow_le_pow_left₀ (by positivity) card 2]

end Slots
