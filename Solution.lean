module
public import GapProofs.Approx

@[expose] public section


open Finset Filter Frozen489 Slots
open scoped Classical Topology
noncomputable section
namespace Erdos489

def mean (A : Set ℕ) (x : ℕ) := GapSumSq A x / x
def clipped (A : Set ℕ) (H x : ℕ) :=
  (∑ i ∈ starts A x with step A i < H, cost A i) / (x:ℝ)

variable {A : Set ℕ}

theorem window (hi : (sievedSet A).Infinite) (H x : ℕ) :
    clipped A H x = acc (fee H (B A)) x / x := by
  have eq := split_fee hi H x
  unfold clipped
  have e := sum_filter_add_sum_filter_not (starts A x) (fun i => H ≤ step A i) (cost A)
  simp only [not_le] at e
  have c : GapSumSq A x = ∑ i ∈ starts A x, cost A i := by
    simp only [GapSumSq, starts, cost, step, Nat.Iio_eq_range,
      Nat.cast_sub ((monoB hi) (Nat.lt_succ_self _)).le]
    rfl
  rw [c, ← e] at eq
  exact congrArg (· / (x:ℝ)) (add_left_cancel eq)

theorem tight_windows (hi : (sievedSet A).Infinite) (ht : Thin A) {ε : ℝ} (ep : 0 < ε) :
    ∃ H, ∀ᶠ x : ℕ in atTop, ∀ h ≥ H, |mean A x - clipped A h x| ≤ ε := by
  obtain ⟨H,hH⟩ := tight hi ht ep
  refine ⟨H,?_⟩
  filter_upwards [hH,eventually_gt_atTop 0] with x hx xp
  intro h ge
  rw [mean,window hi,split_fee hi h x, ← sub_div, add_sub_cancel_right, abs_div,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ x), abs_of_nonneg (sum_nonneg (fun i _ => by unfold cost; positivity)),
    div_le_iff₀ (by positivity)]
  apply le_trans _ hx
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => by unfold cost; positivity)
  exact fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,ge.trans (mem_filter.mp hi).2⟩

theorem convergence (hi : (sievedSet A).Infinite) (ht : Thin A) :
    ∃ L : ℝ, Tendsto (mean A) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  obtain ⟨H,hH⟩ := tight_windows hi ht (show 0 < ε/4 by positivity)
  obtain ⟨l,hl⟩ := nearby ht H (show 0 < ε/4 by positivity)
  obtain ⟨N,h⟩ := eventually_atTop.mp (hH.and hl)
  have near (x : ℕ) (hx : N ≤ x) : |mean A x - l| < ε/2 := by
    have u := abs_le.mp ((h x hx).1 H le_rfl)
    rw [window hi] at u
    have v := abs_lt.mp (h x hx).2
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have a := abs_lt.mp (near m hm)
  have b := abs_lt.mp (near n hn)
  constructor <;> linarith

theorem erdos_489 : Frozen489.erdos_489 := by
  intro A ht hi
  exact convergence hi ht

theorem all_windows (hi : (sievedSet A).Infinite) (ht : Thin A) :
    ∃ L : ℝ, Tendsto (mean A) atTop (𝓝 L) ∧
      ∀ u : ℕ → ℕ, Tendsto u atTop atTop →
      Tendsto (fun x => clipped A (u x) x) atTop (𝓝 L) := by
  obtain ⟨L,hl⟩ := convergence hi ht
  refine ⟨L,hl,fun u hu => Metric.tendsto_nhds.mpr ?_⟩
  intro ε ep
  obtain ⟨H,hH⟩ := tight_windows hi ht (show 0 < ε/2 by positivity)
  filter_upwards [hH,hu.eventually (eventually_ge_atTop H),Metric.tendsto_nhds.mp hl (ε/2)
    (by positivity)] with x h hx vl
  rw [Real.dist_eq,abs_lt] at vl ⊢
  have b := abs_le.mp (h _ hx)
  constructor <;> linarith

end Erdos489
