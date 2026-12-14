module

public import ShiftedCofactor.Powers

/-! # Density estimates from a single reciprocal envelope -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

/-- A harmonic mean-value bound valid for arbitrary subsets of a
dyad and nonnegative completely multiplicative tilts. -/
theorem mean_bound (hd : 0<D) (ht : ∀ n ∈ F, inside D n)
    (hf : mild f) (hb : 0≤B) (he : envelope F f B) :
    log D*(∑ n ∈ F,f n) ≤ 12*charge*B := by
  apply dyad_log hd ht hf hb
  intro j
  exact (mul_le_mul_of_nonneg_left (rem_mass he j) (by positivity : (0:ℝ) ≤ (6/7)^j)).trans
    (mul_le_of_le_one_left hb (pow_le_one₀ (by norm_num) (by norm_num)))

/-- Uniform exception bound for all prime powers on the two sides.
The same estimate holds on any subpopulation admitting the envelope. -/
theorem power_bound (hd : 0<D) (ht : ∀ n ∈ F, inside D n)
    (hf : mild f) (hb : 0≤B) (he : envelope F f B)
    (hn : ∀ n ∈ F,¬capped n h) (hh : 2*x+2 ≤ h) :
    log D*(∑ n ∈ F,f n) ≤ 12*charge*(3*(6/7)^x*B) := by
  apply dyad_log hd ht hf (by positivity)
  intro j
  by_cases hj : j<x
  · have hm := rare_power (x:=x) (j:=j) he hf hb
      (fun _ h => residual_power hn hj hh h)
    apply le_trans (mul_le_mul_of_nonneg_left hm (by positivity))
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hp : (6/7:ℝ)^j ≤ 3*(6/7)^x :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.mp hj)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))
  exact mul_le_mul hp (rem_mass he _) (sum_nonneg fun _ _ => hf.1 _) (by positivity)

theorem layer_envelope (hd : 1<D) (hs : 0<supply D)
    (hk : k ≤ t*supply D) (hk' : k ≤ supply D)
    (hf : mild f) (hx : 0≤X)
    (hb : (∑ p ∈ ⌊2*D⌋₊.primesLE, f p)+9 ≤ supply D+X)
    (ht : ∀ n ∈ F,n ∈ layer D (k+1)) :
    envelope F f (exp (t*X)*coefficient (supply D) k) := by
  intro G j hG
  have ht' : G ⊆ packet ⌊2*D⌋₊ (k-j) := by
    intro m hm
    obtain ⟨ha,n,hn,hb,hc⟩ := hG _ hm
    obtain ⟨hx,hy,hz⟩ := (in_layer hd).mp (ht _ hn)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha,
      (Nat.le_of_dvd (Nat.cast_pos.mp ((zero_lt_one.trans hd).trans hx)) hb).trans
        (Nat.le_floor hy)⟩,by omega⟩
  exact (sum_le_sum_of_subset_of_nonneg ht' (fun m _ _ => hf.1 _)).trans
    (tilted_layer hf hs hk hx hb hk' (Nat.sub_le _ _))

/-- Normalization of the first marginal from the new collision estimate.
The constant works for every sufficiently large dyad and all the
subcritical order layers simultaneously. -/
theorem left_mass : ∀ᶠ D : ℝ in atTop, ∀ k : ℕ, k ≤ supply D →
    harmonicMass (leftBank D (k+1)) ≤
      32*exp 46*log D*harmonicMass (layer D (k+1)) := by
  filter_upwards [layer_lower,eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_gt_atTop 25)]
    with D hd hd' hx hh
  intro k hk
  change log (log D)>25 at hh
  have hs : 0<supply D := by linarith [supply_lower hd']
  have ht (a : ℕ) (ha : a≤k) : harmonicMass (packet ⌊2*D⌋₊ a) ≤
      exp 46*coefficient (supply D) k := by
    have he := tilted_layer (t:=1) reciprocal_mild hs (by rwa [one_mul] : (k:ℝ) ≤ 1*supply D)
      (by norm_num : (0:ℝ) ≤ 46) (primeSupply hd' hx) hk ha
    rw [one_mul] at he
    exact he
  have hu : leftBank D (k+1) ⊆ packet ⌊2*D⌋₊ k ∪ packet ⌊2*D⌋₊ (k-1) := by
    intro n hn
    obtain ⟨hn,h₁|h₂⟩ := mem_filter.mp hn
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,by omega⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hn,by omega⟩)
  have hf : harmonicMass (leftBank D (k+1)) ≤
      harmonicMass (packet ⌊2*D⌋₊ k)+harmonicMass (packet ⌊2*D⌋₊ (k-1)) := by
    unfold harmonicMass
    apply (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)).trans
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
  have hv := mul_le_mul_of_nonneg_left (hd k hk) (exp_pos 46).le
  linarith [ht k le_rfl,ht _ (Nat.sub_le k 1)]

end
end ShiftedCofactor
end
