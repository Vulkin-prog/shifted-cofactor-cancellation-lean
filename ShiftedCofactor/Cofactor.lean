module

public import ShiftedCofactor.ProfileSieve

/-! # Concentration on a single cofactor dyad -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

/-- Scale-by-scale exponential bound already on a single dyad,
including the density of the rough conditioning event. -/
theorem m_profile (ht : 0<η) (ht' : η<1) (ha : ready A h)
    (hF : ∀ n ∈ F,inside A n ∧ rough n h)
    (hw : ∀ n ∈ F,(1+η)*j ≤ level n (ceilingAt j)) :
    harmonicMass F ≤ front*exp (-(perturb η)^2*j)*rho h := by
  have hs : barred h ⊆ ⌊2*A⌋₊.primesLE :=
    Nat.primesLE_mono (Nat.floor_mono (mul_le_mul_of_nonneg_left ha.2.2 (by norm_num)))
  exact filtered_profile ht ht' ha.1 ha.2.1 hs
    (fun n h => ⟨(hF n h).1,rough_iff.mp (hF n h).2⟩) hw

theorem lower_price (ha : ready A h) (ht : 0≤t) (ht' : t≤1) :
    exp ((∑ p ∈ goodPrimes A h, tilt (1-t) ⌊2*A⌋₊ p)+9) ≤
      exp 60*log A*exp (-t*log (log A)) := by
  have he (p) (hp : p ∈ goodPrimes A h) :
      tilt (1-t) ⌊2*A⌋₊ p=(1-t)*(1/(p:ℝ)) := by
    rw [tilt_prime (good_prime hp),ite_eq_left (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).1]
    ring
  have hl := log_pos ha.1
  rw [sum_congr rfl he,← mul_sum,← exp_log hl,log_exp,← exp_add,← exp_add,exp_le_exp]
  change (1-t)*harmonicMass (goodPrimes A h)+9 ≤ _
  rw [good_sum ha]
  have hw := harmonic_nonneg (barred h)
  have hm := mul_le_mul_of_nonneg_left
    (show primeSum (2*A)-harmonicMass (barred h) ≤ log (log A)+12 by
      linarith [doubled_upper ha.1 ha.2.1]) (sub_nonneg.mpr ht')
  linarith

/-- Lower tail of the total order. This estimate may be applied at
fixed h first. Its right-hand side is independent of h. -/
theorem lower_order (ht : 0<η) (ht' : η<1) (ha : ready A h)
    (hF : ∀ n ∈ F,inside A n ∧ rough n h)
    (hw : ∀ n ∈ F,(order n:ℝ) ≤ (1-η)*log (log A)) :
    harmonicMass F ≤ front*exp (-(perturb η)^2*log (log A)) := by
  let a := perturb η
  let z := ⌊2*A⌋₊
  have hA := zero_lt_one.trans ha.1
  have hl := log_pos ha.1
  have ha' : 0<a := by unfold a perturb;positivity
  have he : a<1/2 := by unfold a perturb;linarith
  have hf := tilt_mild (show 0 ≤ 1-a by linarith) (by linarith) z
  have hb := lower_price ha ha'.le (by linarith)
  have hm := right_envelope hf hA hF hb
  have hv := mean_bound hA (fun _ h => (hF _ h).1) hf (by positivity) hm
  let R := (1-η)*log (log A)*log (1-a)
  have hu : exp R*harmonicMass F ≤ ∑ n ∈ F, tilt (1-a) z n := by
    rw [harmonicMass,mul_sum]
    apply sum_le_sum
    intro n hn
    apply markov_lower (by linarith) (by linarith)
    rw [level_all (Nat.le_floor (hF _ hn).1.2)]
    exact hw _ hn
  have hy := (mul_le_mul_of_nonneg_left hu hl.le).trans hv
  have hg := charge_pos
  have hz : exp (-a*log (log A)) ≤ exp R*exp (-a^2*log (log A)) := by
    rw [← exp_add,exp_le_exp]
    unfold R a
    linarith [mul_le_mul_of_nonneg_right (log_lower_gain ht ht') (log_nonneg ha.2.1)]
  have hh := hy.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ exp 60*log A)) (by positivity))
  apply le_of_mul_le_mul_left _ (mul_pos hl (exp_pos R))
  unfold front
  change log A*exp R*harmonicMass F ≤ log A*exp R*(192*charge*exp 60*exp (-a^2*log (log A)))
  linarith only [hh,show 0<log A*exp R*charge*exp 60*exp (-a^2*log (log A)) by positivity]

end
end ShiftedCofactor
end
