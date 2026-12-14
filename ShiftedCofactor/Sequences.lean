module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Sparse

/-! # The sharp sparse limit and the sequential formulation -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

variable {d₀ l v : ℕ → ℝ} {K : ℕ → ℕ}

theorem order_eventually (he : experiment d₀ l v K r) (ht : r<t) :
    ∀ᶠ i in atTop,(K i:ℝ) ≤ t*log (log (d₀ i)) := by
  filter_upwards [he.2.2.2.eventually_lt_const ht,
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp he.1)).eventually (eventually_gt_atTop 0)]
    with i ha hb
  exact ((div_lt_iff₀ hb).mp ha).le

theorem sparse_fit (he : experiment d₀ l v K 0) (hc : margin (1/16) η c) :
    ∀ᶠ i in atTop,fit (d₀ i) (1/16) η (K i-1) := by
  have hp := hc.2.2.1
  filter_upwards [he.1.eventually (fits hc),he.2.2.1,
    order_eventually he (show (0:ℝ)<1/16+η/4 by positivity)] with i h h' h₁
  apply h
  rw [← Nat.cast_succ,show (K i-1).succ=K i by omega]
  exact h₁

theorem sparse_ratio (he : experiment d₀ l v K 0) :
    Tendsto (fun i => ((K i-1:ℕ):ℝ)/supply (d₀ i)) atTop (𝓝 0) := by
  have ht := he.2.2.2.const_mul 2
  rw [mul_zero] at ht
  apply tendsto_const_nhds.squeeze' ht
  · filter_upwards [sparse_fit he small_margin.choose_spec.choose_spec] with i h
    exact div_nonneg (Nat.cast_nonneg _) h.2.2.1.le
  filter_upwards [he.1.eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp he.1)).eventually (eventually_gt_atTop 50)]
    with i hi hh
  change 50<log (log (d₀ i)) at hh
  have hl := supply_lower hi
  have hs : 0<supply (d₀ i) := by linarith
  rw [← mul_div_assoc,div_le_div_iff₀ hs (by linarith)]
  have hu := mul_le_mul (Nat.cast_le.mpr (Nat.sub_le (K i) 1))
    (show log (log (d₀ i)) ≤ 2*supply (d₀ i) by linarith)
    (by linarith) (Nat.cast_nonneg _)
  linarith

/-- Sparse endpoint in Theorem 1.2, for all widening windows.
The collision probability tends to zero without a sieve condition. -/
theorem sparse_recovery (he : experiment d₀ l v K 0) :
    (∀ᶠ i in atTop, 0<normalizer (d₀ i) (l i) (v i) (K i)) ∧
    Tendsto (fun i => risk (d₀ i) (l i) (v i) (K i)) atTop (𝓝 0) := by
  obtain ⟨η,c,hc⟩ := small_margin
  have hv := (band_diverges he.2.1).eventually (eventually_gt_atTop 1)
  constructor
  · filter_upwards [sparse_fit he hc,he.2.2.1,hv] with i hi hp hw
    have hz := layer_pos hi
    rw [Nat.sub_add_cancel hp] at hz
    exact mul_pos hz (zero_lt_one.trans hw)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards with i
    apply ha.trans_le
    exact div_nonneg (sum_nonneg fun _ _ => by positivity)
      (mul_nonneg (harmonic_nonneg _) (harmonic_nonneg _))
  intro a ha
  have ht := (discarded_limit hc.2.2.1).add (residual_vanishes.comp high_scale)
  rw [add_zero] at ht
  obtain ⟨x,hx⟩ := (ht.eventually_lt_const ha).exists
  let h := 2*x+4
  have hw := (((sparse_ratio he).const_mul (2*front)).const_mul (harmonicMass (barred h))).const_add
    (discarded η h x+residualLoss h)
  rw [mul_zero,mul_zero,add_zero] at hw
  filter_upwards [sparse_fit he hc,he.2.2.1,hv,he.2.1.1,
    he.1.eventually (eventually_ge_atTop ((2*exp (exp (h:ℝ)))^2)),
    hw.eventually_lt_const hx] with i hi hp hw hu hh he
  have hs := risk_bound hc hi hh (by unfold h;omega : 2*x+2≤h) hu.1 hu.2 hw.le
  rw [Nat.sub_add_cancel hp] at hs
  exact hs.trans_lt he

/-- Sequential version of the simultaneous recovery and squarefree
statement. The endpoint r=0 is included. -/
theorem positive_recovery (he : experiment d₀ l v K r)
    (hr : 0≤r) (hr' : r<1) (hj : J r<1) (hb : 0<b) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ i in atTop,
      0<normalizer (d₀ i) (l i) (v i) (K i) ∧
      δ*normalizer (d₀ i) (l i) (v i) (K i) ≤
        weightPairs (successful (d₀ i) (K i) b (band (l i) (v i))) := by
  suffices H : ∃ t : ℝ, r≤t ∧ 0<t ∧ t<1 ∧ J t<1 by
    obtain ⟨t,hu,ht,ht',hv⟩ := H
    obtain ⟨ε,δ,R,hε,hδ,_,hR⟩ := all_windows ht ht' hv hb
    refine ⟨δ,hδ,?_⟩
    filter_upwards [he.1.eventually (eventually_ge_atTop R),he.2.1.1,
      he.2.1.2.eventually (eventually_ge_atTop R),he.2.2.1,
      order_eventually he (show r<t+ε by linarith)] with i hd hm hL hk ho
    exact hR _ _ _ hd hm.1 hm.2 hL _ hk ho
  rcases hr.eq_or_lt with hz|hz
  · refine ⟨1/16,by linarith,by norm_num,by norm_num,?_⟩
    have h₀ := log_le_sub_one_of_pos (show (0:ℝ)<1+1/16 by norm_num)
    unfold J
    rw [one_div,log_inv,show (16:ℝ)=2^4 by norm_num,log_pow]
    norm_num
    norm_num at h₀
    linarith [log_two_lt_d9]
  exact ⟨r,le_rfl,hz,hr',hj⟩

end
end ShiftedCofactor
end
