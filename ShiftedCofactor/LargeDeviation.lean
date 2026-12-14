module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Tilt

/-! # Constants and rates for the two profile tails -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

theorem front_pos : 0<front := by
  have := charge_pos
  unfold front
  positivity

theorem log_upper_gain (ht : 0 < η) (ht' : η < 1) (hr : 0≤r) (hr' : r≤1) :
    (r+η/2)*perturb η+(perturb η)^2 ≤ (r+η)*log (1+perturb η) := by
  let a := perturb η
  have ha : 0<a := div_pos ht (by norm_num)
  have hu := log_le_sub_one_of_pos (show 0<(1+a)⁻¹ by positivity)
  rw [log_inv] at hu
  have he : a-a^2 ≤ 1-(1+a)⁻¹ := by
    field_simp
    linarith [pow_pos ha 3]
  have hv : a-a^2 ≤ log (1+a) := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (add_nonneg hr ht.le))
  have h : η=8*a := by unfold a perturb;ring
  change (r+η/2)*a+a^2 ≤ (r+η)*(a-a^2)
  nlinarith [mul_le_mul_of_nonneg_right (show r+η≤2 by linarith)
    (sq_nonneg a),congrArg (fun x => x*a) h]

theorem log_lower_gain (ht : 0 < η) (ht' : η<1) :
    -(perturb η)+(perturb η)^2 ≤ (1-η)*log (1-perturb η) := by
  let a := perturb η
  have ha : 0<a := div_pos ht (by norm_num)
  have hb : a < 1/2 := by unfold a perturb;linarith
  have hu := log_le_sub_one_of_pos (show 0<(1-a)⁻¹ by
    exact inv_pos.mpr (by linarith))
  rw [log_inv] at hu
  have he : -a-2*a^2 ≤ 1-(1-a)⁻¹ := by
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ (by linarith : 0<1-a)]
    nlinarith [mul_le_mul_of_nonneg_right hb.le (sq_nonneg a)]
  have hv : -a-2*a^2 ≤ log (1-a) := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (by linarith : 0≤1-η))
  have h : η=8*a := by unfold a perturb;ring
  change -a+a^2 ≤ (1-η)*(-a-2*a^2)
  rw [h];nlinarith [pow_pos ha 3]

theorem exp_profile (ht : 0<η) (ht' : η<1) (hr : 0≤r) (hr' : r≤1)
    (hb : B≤r+η/2) (hb' : B≤1) (j : ℕ) :
    exp (B*(46+perturb η*(j+13))) ≤
    exp ((r+η)*j*log (1+perturb η))*exp 60*exp (-(perturb η)^2*j) := by
  rw [← exp_add,← exp_add,exp_le_exp]
  have he := log_upper_gain ht ht' hr hr'
  have ha : 0<perturb η := by unfold perturb;positivity
  have hg : perturb η≤1 := by unfold perturb;linarith
  have hx := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) j)
  have hy := mul_le_mul_of_nonneg_right hb (show (0:ℝ)≤perturb η*j by positivity)
  have hz := mul_le_mul_of_nonneg_right hb' (show (0:ℝ)≤perturb η by positivity)
  linarith

/-- Distribution of upper-profile exceptions on the conditioned divisor
layer. No joint distribution theorem for the primes is needed. -/
theorem d_profile (ht : 0<η) (ht' : η<1) (hr : 0≤r) (hr' : r+η/2≤1)
    (hd : 1<D) (hx : 1≤log D) (hs : 0<supply D)
    (hk : k ≤ (r+η/2)*supply D)
    (hl : coefficient (supply D) k ≤ 16*log D*harmonicMass (layer D (k+1)))
    (hF : ∀ n ∈ F,n ∈ layer D (k+1))
    (hw : ∀ n ∈ F,(r+η)*j ≤ level n (ceilingAt j)) :
    harmonicMass F ≤ front*exp (-(perturb η)^2*j)*harmonicMass (layer D (k+1)) := by
  let a := perturb η
  let z := ceilingAt j
  have ha : 0<a := by unfold a perturb;positivity
  have he : a≤1/2 := by unfold a perturb;linarith
  have hf := tilt_mild (show 0 ≤ 1+a by positivity) (by linarith) z
  have hm := weighted_upper ha.le (P:=⌊2*D⌋₊.primesLE) (fun _ h => (Nat.mem_primesLE.mp h).2) z
  have hn : (∑ p ∈ ⌊2*D⌋₊.primesLE, tilt (1+a) z p)+9 ≤ supply D+(46+a*(j+13)) := by
    have hp := primeSupply hd hx
    unfold primeSum at hp
    linarith [mul_le_mul_of_nonneg_left (show harmonicMass z.primesLE≤(j:ℝ)+13 from log_Z j) ha.le]
  have hk' := hk.trans (mul_le_of_le_one_left hs.le hr')
  have hu := layer_envelope hd hs hk hk' hf (by positivity) hn hF
  have hv := mean_bound (zero_lt_one.trans hd) (fun n h =>
    show inside D n from ⟨((in_layer hd).mp (hF n h)).1,((in_layer hd).mp (hF n h)).2.1⟩)
    hf (mul_nonneg (exp_pos _).le (coefficient_pos hs k).le) hu
  let R := (r+η)*j*log (1+a)
  have hb : exp R*harmonicMass F ≤ ∑ n ∈ F, tilt (1+a) z n := by
    rw [harmonicMass,mul_sum]
    exact sum_le_sum fun _ h => markov_upper ha.le (hw _ h)
  have hy := (mul_le_mul_of_nonneg_left hb (log_pos hd).le).trans hv
  have ht₀ := harmonic_nonneg (layer D (k+1))
  have hg := charge_pos
  have hz := mul_le_mul (exp_profile ht ht' hr (by linarith) le_rfl hr' j)
    hl (coefficient_pos hs k).le (by positivity)
  apply le_of_mul_le_mul_left _ (mul_pos (log_pos hd) (exp_pos R))
  have hh := hy.trans (mul_le_mul_of_nonneg_left hz (by positivity))
  unfold front
  unfold R a at *
  linarith only [hh]

end
end ShiftedCofactor
end
