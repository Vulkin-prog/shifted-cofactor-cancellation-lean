module

public import ShiftedCofactor.LargeDeviation
public import ShiftedCofactor.SquareDensity

/-! # Upper profiles under arbitrary fixed prime exclusions -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}


theorem filtered_envelope (hf : mild f) (ha : 0<A)
    (ht : ∀ n ∈ F,inside A n ∧ allowed P n)
    (hb : exp ((∑ p ∈ ⌊2*A⌋₊.primesLE \ P, f p)+9) ≤ B) :
    envelope F f B := by
  intro G j hg
  have hp (p) (h : p ∈ ⌊2*A⌋₊.primesLE \ P) : p.Prime :=
    (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2
  apply le_trans _ hb
  apply le_trans _ (euler_log hf hp)
  apply euler_sum hf hp
  intro m hm
  obtain ⟨hu,n,hn,hv,_⟩ := hg _ hm
  obtain ⟨hi,hr⟩ := ht _ hn
  refine ⟨hu,fun p hm => ?_⟩
  have hq := (Nat.dvd_of_mem_primeFactors hm).trans hv
  exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨
    (Nat.le_of_dvd (inside_pos ha hi) hq).trans (Nat.le_floor hi.2),
    Nat.prime_of_mem_primeFactors hm⟩,fun he => hr p he hq⟩

theorem filtered_price (ha : 1<A) (hl : 1≤log A) (hs : P ⊆ ⌊2*A⌋₊.primesLE)
    (ht : 0≤t) (j : ℕ) :
    exp ((∑ p ∈ ⌊2*A⌋₊.primesLE \ P, tilt (1+t) (ceilingAt j) p)+9) ≤
    exp (46+t*(j+13))*log A*sieveMass P := by
  have hp (p) (h : p ∈ P) : p.Prime := (Nat.mem_primesLE.mp (hs h)).2
  have hw := euler_log (P:=P) reciprocal_mild hp
  rw [prod_inv_distrib] at hw
  have hv : exp (-harmonicMass P-9) ≤ sieveMass P := by
    rw [show -harmonicMass P-9=-(harmonicMass P+9) by ring,
      exp_neg,inv_le_comm₀ (exp_pos _) (sieveMass_pos hp)]
    exact hw
  have h₁ := log_pos ha
  have hh := weighted_upper ht (P:=⌊2*A⌋₊.primesLE \ P)
    (fun _ h => (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2) (ceilingAt j)
  have h₂ : harmonicMass (⌊2*A⌋₊.primesLE \ P)=primeSum (2*A)-harmonicMass P :=
    sum_sdiff_eq_sub hs
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [← exp_log h₁,← exp_add,← exp_add,exp_le_exp]
  linarith [doubled_upper ha hl,mul_le_mul_of_nonneg_left (log_Z j) ht]

theorem filtered_profile (ht : 0<η) (ht' : η<1) (ha : 1<A) (hx : 1≤log A)
    (hs : P ⊆ ⌊2*A⌋₊.primesLE)
    (hF : ∀ n ∈ F,inside A n ∧ allowed P n)
    (hw : ∀ n ∈ F,(1+η)*j ≤ level n (ceilingAt j)) :
    harmonicMass F ≤ front*exp (-(perturb η)^2*j)*sieveMass P := by
  let a := perturb η
  let z := ceilingAt j
  have hA := zero_lt_one.trans ha
  have hl := log_pos ha
  have hp := sieveMass_pos (P:=P) (fun _ h => (Nat.mem_primesLE.mp (hs h)).2)
  have ha' : 0<a := by unfold a perturb;positivity
  have he : a≤1/2 := by unfold a perturb;linarith
  have hf := tilt_mild (show 0 ≤ 1+a by positivity) (by linarith) z
  have hb := filtered_price ha hx hs ha'.le j
  have hm := filtered_envelope hf hA hF hb
  have hv := mean_bound hA (fun _ h => (hF _ h).1) hf (by positivity) hm
  let R := (1+η)*j*log (1+a)
  have hu : exp R*harmonicMass F ≤ ∑ n ∈ F, tilt (1+a) z n := by
    rw [harmonicMass,mul_sum]
    exact sum_le_sum fun _ h => markov_upper ha'.le (hw _ h)
  have hy := (mul_le_mul_of_nonneg_left hu hl.le).trans hv
  have hg := charge_pos
  have hz := exp_profile ht ht' (r:=1) (by norm_num) le_rfl (B:=1)
    (by linarith) le_rfl j
  rw [one_mul] at hz
  have hh := hy.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hz hl.le) hp.le) (by positivity))
  apply le_of_mul_le_mul_left _ (mul_pos hl (exp_pos R))
  unfold front
  unfold R a at *
  linarith only [hh,show 0<log A*exp ((1+η)*j*log (1+perturb η))*charge*
    exp 60*exp (-(perturb η)^2*j)*sieveMass P by positivity]

end
end ShiftedCofactor
end
