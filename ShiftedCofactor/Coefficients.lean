module

public import ShiftedCofactor.Erasures
public import ShiftedCofactor.LayerLower

/-! # Uniform upper estimates with a prime tilt -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

theorem power_error (hf : mild f) (hp : p.Prime) (k : ℕ) :
    (∑ j ∈ range k, f p^(j+1)) ≤ f p+9*(1/(p:ℝ)^2) := by
  have hv := mild_lt hf hp
  have h₁ := hf.1 p
  have ht := hasSum_geometric_of_lt_one h₁ (hv.trans_lt (by norm_num))
  have hs := (ht.summable.sum_le_tsum (range k) (fun j _ => by positivity)).trans_eq ht.tsum_eq
  have hu : (∑ j ∈ range k, f p^(j+1)) = f p*∑ j ∈ range k, f p^j := by
    rw [mul_sum];simp_rw [pow_succ']
  rw [hu]
  apply (mul_le_mul_of_nonneg_left hs h₁).trans
  rw [← div_eq_mul_inv, div_le_iff₀ (by linarith : 0<1-f p)]
  have he := pow_le_pow_left₀ h₁ (hf.2 p hp) 2
  rw [div_pow,div_eq_mul_one_div] at he
  nlinarith [mul_le_mul_of_nonneg_right hv (show (0:ℝ) ≤ 1/(p:ℝ)^2 by positivity)]

theorem erasure_price (hf : mild f) (k n j : ℕ) :
    (∑ v ∈ markedAt (packet n k) j, f v.1) ≤
    (∑ p ∈ n.primesLE,f p^(j+1)) * ∑ m ∈ packet n (k-(j+1)), f m := by
  calc
    _ ≤ ∑ p ∈ n.primesLE, ∑ m ∈ remainders (packet n k) j, f p^(j+1)*f m := by
      apply erase_box (fun p m => mul_nonneg (pow_nonneg (hf.1 p) _) (hf.1 m))
      · intro v h
        obtain ⟨ha,hb,hc,_⟩ := erasure h
        have hd := (mem_sigma.mp (mem_sigma.mp (mem_filter.mp h).1).2).1
        exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hb (Nat.dvd_of_mem_primeFactors hd)).trans
          (mem_Ioc.mp (mem_filter.mp ha).1).2,hc⟩
      intro v h
      exact (congrArg f (erasure h).2.2.2.1).symm.trans (by rw [map_mul,map_pow]) |>.le
    _ ≤ _ := by
      simp_rw [← mul_sum,← sum_mul]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (fun _ h => remnant_layer h) (fun m _ _ => hf.1 m))
        (sum_nonneg fun p _ => pow_nonneg (hf.1 p) _)

theorem empty_layer (hm : 0<m) (ho : order m=0) : m=1 := by
  have ht := recover hm
  rw [card_eq_zero.mp ((labels_card m).trans ho),prod_empty] at ht
  exact ht.symm

/-- A uniform factorial bound, with the leading prime sum unchanged.
The total correction for every higher prime power is at most nine. -/
theorem packet_upper (hf : mild f) (hk : k ≤ L)
    (hb : (∑ p ∈ n.primesLE, f p)+9 ≤ L) :
    (∑ m ∈ packet n k,f m) ≤ coefficient L k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _|k
    · have ht : packet n 0 ⊆ {1} := fun m h => mem_singleton.mpr
        (empty_layer (mem_Ioc.mp (mem_filter.mp h).1).1 (mem_filter.mp h).2)
      apply le_trans (sum_le_sum_of_subset_of_nonneg ht (fun m _ _ => hf.1 m))
      simp [coefficient_zero]
    rw [Nat.cast_succ] at hk
    have hl : 0<L := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hk₀ : (k:ℝ) ≤ L := by linarith
    have hp (j : ℕ) :
        (∑ v ∈ markedAt (packet n (k+1)) j, f v.1) ≤
        (∑ p ∈ n.primesLE,f p^(j+1))*coefficient L k := by
      have hj : (k+1)-(j+1) ≤ k := by omega
      apply (erasure_price hf (k+1) n j).trans
      apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun p _ => pow_nonneg (hf.1 p) _)
      exact (ih _ (by omega) ((Nat.cast_le.mpr hj).trans hk₀)).trans
        (coefficient_mono hk₀ hj)
    have he : (∑ j ∈ range (k+1), ∑ p ∈ n.primesLE,f p^(j+1)) ≤ L := by
      rw [sum_comm]
      have ht := sum_le_sum (s:=n.primesLE) (fun p h =>
        power_error hf (Nat.mem_primesLE.mp h).2 (k+1))
      rw [sum_add_distrib,← mul_sum] at ht
      linarith [prime_sq (P:=n.primesLE) (fun _ h => (Nat.mem_primesLE.mp h).2)]
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<k+1 by positivity)
    rw [coefficient_step,← Nat.cast_succ,weighted_layer]
    apply (sum_le_sum (fun j _ => hp j)).trans
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right he (coefficient_pos hl k).le

theorem primeSupply (hd : 1<D) (hx : 1≤log D) :
    primeSum (2*D)+9 ≤ supply D+46 := by
  have hh : 1<2*D := by linarith
  have he := log_mul (x:=2) (y:=D) (by norm_num) (by linarith)
  have hu : 1 ≤ log (2*D) := by linarith [log_nonneg (show (1:ℝ)≤2 by norm_num)]
  have ht := log_le_log (show 0<log (2*D) by linarith)
    (show log (2*D) ≤ 2*log D by linarith [log_two_lt_d9])
  rw [log_mul (x:=2) (y:=log D) (by norm_num) (by linarith)] at ht
  linarith [mertens_upper hh hu, supply_lower hd, log_two_lt_d9]

theorem tilted_layer (hf : mild f) (hs : 0<supply D) (hk : k ≤ t*supply D)
    (hx : 0 ≤ X) (hb : (∑ p ∈ ⌊2*D⌋₊.primesLE, f p)+9 ≤ supply D+X)
    (hk' : k ≤ supply D) (ha : a≤k) :
    (∑ m ∈ packet ⌊2*D⌋₊ a,f m) ≤ exp (t*X)*coefficient (supply D) k := by
  have he : k ≤ supply D+X := by linarith
  exact (packet_upper hf ((Nat.cast_le.mpr ha).trans he) hb).trans
    ((coefficient_mono he ha).trans (factorial_ratio hs hk (by positivity) hx le_rfl))

end
end ShiftedCofactor
end
