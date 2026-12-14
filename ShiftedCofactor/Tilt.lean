module

public import ShiftedCofactor.Transfer

/-! # Multiplicative tilts and exponential tail inequalities -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

theorem level_sum (n z : ℕ) : level n z=n.factorization.sum
    (fun p i => if p≤z then i else 0) := by
  have ht : level n z = ∑ i ∈ labels n, if i.1≤z then 1 else (0:ℕ) := by
    simp [level,small]
  rw [ht,labels,sum_sigma]
  unfold Finsupp.sum
  apply sum_congr rfl
  intro p h
  by_cases he : p≤z <;> simp [he]

theorem level_mul (hx : x≠0) (hy : y≠0) (z : ℕ) :
    level (x*y) z=level x z+level y z := by
  rw [level_sum,Nat.factorization_mul hx hy,level_sum,level_sum]
  exact Finsupp.sum_add_index' (by simp) (by intro i a b;split <;> simp)

theorem level_prime (hp : p.Prime) (z : ℕ) : level p z=if p ≤ z then 1 else 0 := by
  rw [level_sum,hp.factorization,Finsupp.sum_single_index]
  simp

theorem level_all (hn : n≤z) : level n z=order n := by
  have he : small n z=labels n := filter_true_of_mem (fun i h =>
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp (mem_sigma.mp h).1).2.2)
      (Nat.dvd_of_mem_primeFactors (mem_sigma.mp h).1)).trans hn)
  rw [level,he,labels_card]

/-- A prime tilt affecting the order up to a cutoff only. -/
def tilt (y : ℝ) (z : ℕ) : ℕ →* ℝ where
  toFun n := y^level n z / n
  map_one' := by simp [level_sum]
  map_mul' := by
    intro m n
    by_cases hm : m=0
    · simp [hm]
    by_cases hn : n=0
    · simp [hn]
    rw [level_mul hm hn,pow_add,Nat.cast_mul]
    ring

theorem tilt_apply (y : ℝ) (z n : ℕ) : tilt y z n=y^level n z / n := rfl

theorem tilt_prime (hp : p.Prime) (z : ℕ) (t : ℝ) :
    tilt t z p=(if p≤z then t else 1)/(p:ℝ) := by
  rw [tilt_apply,level_prime hp]
  split <;> simp

theorem tilt_mild (ht : 0≤t) (ht' : t≤3/2) (z : ℕ) : mild (tilt t z) := by
  constructor
  · intro n
    rw [tilt_apply]
    positivity
  intro p h
  rw [tilt_prime h]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  split <;> linarith

theorem weighted_upper (ht : 0 ≤ t) (hp : ∀ p ∈ P,Nat.Prime p) (z : ℕ) :
    (∑ p ∈ P, tilt (1+t) z p) ≤ harmonicMass P+t*harmonicMass z.primesLE := by
  have he (p) (h : p ∈ P) : tilt (1+t) z p=1/(p:ℝ)+
      if p≤z then t*(1/(p:ℝ)) else 0 := by
    rw [tilt_prime (hp p h)]
    split <;> ring
  rw [sum_congr rfl he,sum_add_distrib,← sum_filter,← mul_sum]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ ht
  exact sum_le_sum_of_subset_of_nonneg (fun p h => Nat.mem_primesLE.mpr
    ⟨(mem_filter.mp h).2,hp _ (mem_filter.mp h).1⟩) (fun _ _ _ => by positivity)

theorem log_Z (j : ℕ) : harmonicMass (ceilingAt j).primesLE ≤ (j:ℝ)+13 := by
  let E := exp ((j:ℝ)+1)
  have he : 1 ≤ E := one_le_exp (by positivity)
  have hp : 1<2*exp E := by linarith [add_one_le_exp E]
  have hh : log (2*exp E)=log 2+E := by rw [log_mul (by norm_num) (exp_pos E).ne',log_exp]
  have hs : 1≤log (2*exp E) := by linarith [log_nonneg (show (1:ℝ)≤2 by norm_num)]
  have ht := log_le_log (show 0<log (2*exp E) by linarith)
    (show log (2*exp E) ≤ 2*E by linarith [log_two_lt_d9])
  rw [log_mul (x:=2) (y:=E) (by norm_num) (by linarith)] at ht
  change primeSum (2*exp E) ≤ _
  linarith [mertens_upper hp hs,log_two_lt_d9,show log E=j+1 by unfold E;rw [log_exp]]

theorem markov_upper (ht : 0 ≤ t) (hn : X≤level n z) :
    exp (X*log (1+t))*(1/(n:ℝ)) ≤ tilt (1+t) z n := by
  rw [tilt_apply,← mul_div_assoc,mul_one,← exp_log (show 0<1+t by positivity),
    log_exp,← exp_natCast_mul]
  exact div_le_div_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn (log_nonneg (by linarith)))) (Nat.cast_nonneg _)

theorem markov_lower (ht : 0 < t) (ht' : t≤1) (hn : level n z ≤ X) :
    exp (X*log t)*(1/(n:ℝ)) ≤ tilt t z n := by
  rw [tilt_apply,← mul_div_assoc,mul_one,← exp_log ht,log_exp,← exp_natCast_mul]
  exact div_le_div_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_right hn (log_nonpos ht.le ht'))) (Nat.cast_nonneg _)

end
end ShiftedCofactor
end
