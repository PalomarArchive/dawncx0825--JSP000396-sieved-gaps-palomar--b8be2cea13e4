module
public import GapProofs.Crowd

@[expose] public section


open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Slots
variable {A : Set ℕ} {c : ℝ} {K : ℕ}

def span (A : Set ℕ) (c : ℝ) (a d : ℕ) : ℝ :=
  Real.sqrt (r A a) * Real.sqrt (r A d) / c

def Fits (A : Set ℕ) (c : ℝ) (p : Pt) (a d : ℕ) :=
  a ∣ p.1 ∧ d ∣ p.2 ∧ (p.2:ℝ) - p.1 ≤ span A c a d

theorem pack_all (cp : 0 < c) (U : Finset Pt) (J : Finset ℕ) (vj : Valid A J)
    {x : ℕ} (xp : 0 < x)
    (h : ∀ p ∈ U, 0 < p.1 ∧ p.1 < p.2 ∧ p.1 ≤ 2*x ∧ Nat.gcd p.1 p.2 < K ∧
        ∃ a ∈ J, ∃ d ∈ J, Fits A c p a d) :
    (U.card:ℝ) ≤ K * ((8*x/c)*(∑ a ∈ J, wt A a)^2 + (J.card:ℝ)^2) := by
  let Y := fun t : Pt => U.filter (fun p => Fits A c p t.1 t.2)
  have co : (U.card:ℝ) ≤ ∑ t ∈ J ×ˢ J, ((Y t).card:ℝ) := by
    apply cover
    intro p hp
    obtain ⟨a,ha,d,hd,f⟩ := (h p hp).2.2.2.2
    exact ⟨(a,d),mem_product.mpr ⟨ha,hd⟩,mem_filter.mpr ⟨hp,f⟩⟩
  have cy (t : Pt) (ht : t ∈ J ×ˢ J) : ((Y t).card:ℝ) ≤
      (K:ℝ) * (8*x/c * (wt A t.1 * wt A t.2) + 1) := by
    obtain ⟨ha,hd⟩ := mem_product.mp ht
    have ap := (vj t.1 ha).1
    have dp := (vj t.2 hd).1
    have ra := rp (vj t.1 ha)
    have rd := rp (vj t.2 hd)
    have sd : 0 < span A c t.1 t.2 := by unfold span; positivity
    have es : 4 * (2*(x:ℝ)) * span A c t.1 t.2 / (t.1 * (t.2:ℝ)) =
        8*x/c * (wt A t.1 * wt A t.2) := by
      unfold span wt
      field_simp
      ring
    rw [← es]
    apply capacity _ (by positivity) sd ap dp
    · intro p hp
      obtain ⟨pm,h1,h2,h3⟩ := mem_filter.mp hp
      obtain ⟨l,v,u,_⟩ := h p pm
      exact ⟨l,v,by exact_mod_cast u,h3,h1,h2⟩
    exact fun p hp => (h p (mem_filter.mp hp).1).2.2.2.1
  apply (co.trans (sum_le_sum cy)).trans
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,mul_one,
    sum_product, sq, sum_mul]
  simp_rw [mul_sum]
  exact le_of_eq (by ring)

def rich (A : Set ℕ) (c : ℝ) (b g : ℕ) :=
  (Ioo b (b+g)).filter (big A c g)

def pairs (A : Set ℕ) (c : ℝ) (K b g : ℕ) := good K (rich A c b g)

theorem gap_pairs (P : Proper A) (ht : Thin A) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, 0 < K ∧ ∀ᶠ g : ℕ in atTop,
    ∀ b : ℕ, hole A b g → g ≤ b ∧ c^2 * (g:ℝ)^2 ≤ 4 * ((pairs A c K b g).card:ℝ) := by
  obtain ⟨c,cp,hc⟩ := candidates P ht
  obtain ⟨K,kp,hk⟩ := crowd cp
  obtain ⟨m,hm⟩ := eventually_atTop.mp (thin_bound ht (show 0 < c^2/4 by positivity))
  refine ⟨c,cp,K,kp,?_⟩
  filter_upwards [hc,hk,eventually_ge_atTop m,eventually_gt_atTop 0] with g u v gm gp
  intro b he
  obtain ⟨T,ct,rt⟩ := u b he
  constructor
  · by_contra! gg
    have pos : 0 < (T.card:ℝ) := (mul_pos cp (by positivity : (0:ℝ)<g)).trans_le ct
    obtain ⟨y,hy⟩ := card_pos.mp (by exact_mod_cast pos : 0<T.card)
    obtain ⟨yl,yu,a,ma,d,l⟩ := rt y hy
    have ax := Nat.le_of_dvd (by omega : 0 < y) d
    have cl : c*g ≤ (r A (2*g):ℝ) := l.trans (Nat.cast_le.mpr (rm A (by omega)))
    have lo := pow_le_pow_left₀ (by positivity) cl 2
    have hi := hm (2*g) (by omega)
    push_cast at hi
    have ge : (g:ℝ) ≤ (g:ℝ)^2 := by
      have : (1:ℝ) ≤ g := by exact_mod_cast gp
      nlinarith
    have cg : 0 < c^2*(g:ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_left ge (sq_nonneg c)]
  · apply (v b T (fun y hy => mem_Ico.mpr ⟨(rt y hy).1.le,(rt y hy).2.1⟩) ct).trans
    have sub : T ⊆ rich A c b g := by
      intro y hy
      obtain ⟨l,u,d⟩ := rt y hy
      exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨l,u⟩,d⟩
    have ss : good K T ⊆ pairs A c K b g := filter_subset_filter _ (product_subset_product sub sub)
    gcongr

theorem reach {x b g n : ℕ} (cp : 0 < c) (bx : b < x) (gb : g ≤ b)
    (h : (n:ℝ) ≤ c*g) (p : Pt) (hp : p ∈ pairs A c K b g) :
    let J := (upto A (2*x)).filter (fun a => n ≤ r A a)
    0 < p.1 ∧ p.1 < p.2 ∧ p.1 ≤ 2*x ∧ Nat.gcd p.1 p.2 < K ∧
    ∃ a ∈ J, ∃ d ∈ J, Fits A c p a d := by
  intro J
  obtain ⟨pm,lt,gc⟩ := mem_filter.mp hp
  have extract (v : ℕ) (hv : v ∈ rich A c b g) :
      b < v ∧ v < b+g ∧ ∃ a ∈ J, a ∣ v ∧ c*g ≤ (r A a:ℝ) := by
    obtain ⟨hi,a,ma,ad,ar⟩ := mem_filter.mp hv
    obtain ⟨l,u⟩ := mem_Ioo.mp hi
    have av := Nat.le_of_dvd (by omega : 0 < v) ad
    exact ⟨l,u,a,mem_filter.mpr ⟨upt.mpr ⟨ma,by omega⟩,by exact_mod_cast h.trans ar⟩,ad,ar⟩
  obtain ⟨l,u,a,ha,ad,ar⟩ := extract _ (mem_product.mp pm).1
  obtain ⟨l',u',d,hd,dd,dr⟩ := extract _ (mem_product.mp pm).2
  refine ⟨by omega,lt,by omega,gc,a,ha,d,hd,ad,dd,?_⟩
  have dif : (p.2:ℝ) - p.1 ≤ g := by rw [sub_le_iff_le_add]; exact_mod_cast (by omega : p.2 ≤ g+p.1)
  apply dif.trans
  rw [span,le_div_iff₀ cp,mul_comm]
  have bnd := mul_le_mul ar dr (by positivity) (by positivity)
  simpa [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_mul_self (by positivity : 0 ≤ c*(g:ℝ))] using
    (Real.sqrt_le_sqrt bnd)

end Slots
