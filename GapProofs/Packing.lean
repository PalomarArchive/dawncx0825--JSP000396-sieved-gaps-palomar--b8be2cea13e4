module
public import Challenge
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section


open Finset
open scoped Classical
noncomputable section
namespace Slots

theorem cover {α β : Type} [DecidableEq α] (u : Finset α) (s : Finset β) (f : β → Finset α)
    (h : ∀ x ∈ u, ∃ k ∈ s, x ∈ f k) :
    (u.card : ℝ) ≤ ∑ k ∈ s, ((f k).card : ℝ) := by
  have hb : u ⊆ s.biUnion f := fun x hx => mem_biUnion.mpr (h x hx)
  exact_mod_cast (card_le_card hb).trans card_biUnion_le

theorem slots {α : Type} (s : Finset α) (f : α → ℝ) (B : ℝ)
    (bound : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ B)
    (sep : ∀ x ∈ s, ∀ y ∈ s, f x < f y + 1 → f y < f x + 1 → x = y)
    (hB : 0 ≤ B) : (s.card : ℝ) ≤ B + 1 := by
  have h : s.card ≤ (range (⌊B⌋₊ + 1)).card := by
    apply card_le_card_of_injOn (fun x => ⌊f x⌋₊)
    · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (bound x hx).2))
    intro x hx y hy hxy
    change ⌊f x⌋₊ = ⌊f y⌋₊ at hxy
    apply sep x hx y hy
    · have h' := Nat.lt_floor_add_one (f x)
      rw [hxy] at h'
      exact h'.trans_le (by gcongr; exact Nat.floor_le (bound y hy).1)
    · have h' := Nat.lt_floor_add_one (f y)
      rw [← hxy] at h'
      exact h'.trans_le (by gcongr; exact Nat.floor_le (bound x hx).1)
  rw [card_range] at h
  exact (show (s.card : ℝ) ≤ (⌊B⌋₊ : ℝ) + 1 by exact_mod_cast h).trans
    (add_le_add_left (Nat.floor_le hB) 1)

abbrev Pt := ℕ × ℕ

def key (X D T : ℝ) (p : Pt) : ℝ :=
  T * (X * (p.2 - (p.1 : ℝ))) / (D * p.1 + X * (p.2 - (p.1 : ℝ)))

theorem keysep {X D : ℝ} (hx : 0 < X) (hd : 0 < D) {a d : ℕ}
    (ha : 0 < a) (hb : 0 < d) (p q : Pt)
    (hp : 0 < p.1 ∧ p.1 < p.2 ∧ (p.1 : ℝ) ≤ X ∧ (p.2 : ℝ) - p.1 ≤ D ∧ a ∣ p.1 ∧ d ∣ p.2)
    (hq : 0 < q.1 ∧ q.1 < q.2 ∧ (q.1 : ℝ) ≤ X ∧ (q.2 : ℝ) - q.1 ≤ D ∧ a ∣ q.1 ∧ d ∣ q.2)
    (hlt : p.2*q.1 < p.1*q.2) :
    key X D (4*X*D / (a*d : ℝ)) p + 1 ≤ key X D (4*X*D / (a*d : ℝ)) q := by
  obtain ⟨hp,hp',pu,pv,pa,pd⟩ := hp
  obtain ⟨hq,hq',qu,qv,qa,qd⟩ := hq
  have b : (a:ℝ)*d ≤ (p.1:ℝ)*q.2 - (p.2:ℝ)*q.1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (Nat.le_sub_iff_add_le hlt.le).mp
      (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
        (Nat.dvd_sub (Nat.mul_dvd_mul pa qd) (by rw [mul_comm p.2]; exact Nat.mul_dvd_mul qa pd)))
  have pp : (0:ℝ) < p.1 := by exact_mod_cast hp
  have qq : (0:ℝ) < q.1 := by exact_mod_cast hq
  have pp' : (p.1:ℝ) < p.2 := by exact_mod_cast hp'
  have qq' : (q.1:ℝ) < q.2 := by exact_mod_cast hq'
  have cp : 0 < D*p.1 + X*(p.2-(p.1:ℝ)) := by positivity
  have cq : 0 < D*q.1 + X*(q.2-(q.1:ℝ)) := by positivity
  have ep : D*p.1 + X*(p.2-(p.1:ℝ)) ≤ 2*X*D := by
    nlinarith [mul_le_mul_of_nonneg_left pu hd.le, mul_le_mul_of_nonneg_left pv hx.le]
  have eq : D*q.1 + X*(q.2-(q.1:ℝ)) ≤ 2*X*D := by
    nlinarith [mul_le_mul_of_nonneg_left qu hd.le, mul_le_mul_of_nonneg_left qv hx.le]
  have hh := mul_le_mul b (mul_le_mul ep eq cq.le (by positivity)) (mul_pos cp cq).le
    (by exact le_trans (by positivity) b)
  unfold key
  field_simp
  linarith only [hh]

theorem same {p q : Pt} (hp : 0 < p.1) (hg : Nat.gcd p.1 p.2 = Nat.gcd q.1 q.2)
    (he : p.2*q.1 = p.1*q.2) : p = q := by
  have eq : p.1 * Nat.gcd q.1 q.2 = Nat.gcd p.1 p.2 * q.1 := by
    rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_right, he]
  rw [← hg, mul_comm (Nat.gcd _ _)] at eq
  have h := Nat.mul_right_cancel (Nat.gcd_pos_of_pos_left _ hp) eq
  rw [← h, mul_comm p.2] at he
  exact Prod.ext h (Nat.mul_left_cancel hp he)

theorem capacity (s : Finset Pt) {a d K : ℕ} {X D : ℝ} (hx : 0 < X) (hd : 0 < D)
    (ha : 0 < a) (hb : 0 < d)
    (h : ∀ p ∈ s, 0 < p.1 ∧ p.1 < p.2 ∧ (p.1 : ℝ) ≤ X ∧ (p.2 : ℝ) - p.1 ≤ D ∧
      a ∣ p.1 ∧ d ∣ p.2)
    (hg : ∀ p ∈ s, Nat.gcd p.1 p.2 < K) :
    (s.card : ℝ) ≤ K * (4*X*D / (a*d : ℝ) + 1) := by
  let T := 4*X*D / (a*d : ℝ)
  have tpos : 0 ≤ T := by unfold T; positivity
  let F := fun k => s.filter (fun p => Nat.gcd p.1 p.2 = k)
  have c (k : ℕ) : ((F k).card : ℝ) ≤ T + 1 := by
    refine slots _ (key X D T) _ ?_ ?_ tpos
    · intro p hp
      obtain ⟨p1,p2,_⟩ := h p (mem_filter.mp hp).1
      have ps : (p.1:ℝ) < p.2 := by exact_mod_cast p2
      have pp : (0:ℝ) < p.1 := by exact_mod_cast p1
      unfold key
      refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
      rw [mul_add T]
      exact le_add_of_nonneg_left (by positivity)
    intro p hp q hq f g
    obtain ⟨pm,pe⟩ := mem_filter.mp hp
    obtain ⟨qm,qe⟩ := mem_filter.mp hq
    rcases lt_trichotomy (p.2*q.1) (p.1*q.2) with l|l|l
    · exact False.elim ((not_le.mpr g) (keysep hx hd ha hb p q (h p pm) (h q qm) l))
    · exact same (h p pm).1 (pe.trans qe.symm) l
    · exact False.elim ((not_le.mpr f) (keysep hx hd ha hb q p (h q qm) (h p pm)
        (by rw [mul_comm q.2, mul_comm q.1]; exact l)))
  apply (cover s (range K) F (fun p hp => ⟨_,mem_range.mpr (hg p hp),mem_filter.mpr ⟨hp,rfl⟩⟩)).trans
  exact (sum_le_sum (fun k _ => c k)).trans (by simp [T, mul_add])

theorem many {s : Finset ℕ} {b g a : ℕ} (ha : 0 < a)
    (h : ∀ v ∈ s, b ≤ v ∧ v ≤ b+g ∧ a ∣ v) :
    (s.card : ℝ) ≤ (g:ℝ) / a + 1 := by
  have aa : (0:ℝ) < a := by exact_mod_cast ha
  apply slots _ (fun n : ℕ => ((n:ℝ)-b)/a) _ _ _ (by positivity)
  · intro n hn
    obtain ⟨l,u,_⟩ := h n hn
    refine ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast l)) aa.le, ?_⟩
    apply div_le_div_of_nonneg_right _ aa.le
    rw [sub_le_iff_le_add, add_comm]; exact_mod_cast u
  have aux (n : ℕ) (hn : n ∈ s) (m : ℕ) (hm : m ∈ s)
      (he : ((m:ℝ)-b)/a < ((n:ℝ)-b)/a + 1) : m ≤ n := by
    by_contra! hmn
    have hv : a ≤ m-n := Nat.le_of_dvd (by omega) (Nat.dvd_sub (h m hm).2.2 (h n hn).2.2)
    have hc : (a:ℝ)+n ≤ m := by exact_mod_cast ((Nat.le_sub_iff_add_le hmn.le).mp hv)
    field_simp at he
    linarith
  exact fun n hn m hm h1 h2 => le_antisymm (aux m hm n hn h1) (aux n hn m hm h2)

end Slots
