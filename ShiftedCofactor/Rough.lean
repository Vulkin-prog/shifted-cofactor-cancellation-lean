module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Tilt

/-! # Finite sieve, roughness and the cofactor envelope -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

theorem barred_prime (h : ℕ) (hp : p ∈ barred h) : p.Prime :=
  (Nat.mem_primesLE.mp hp).2

theorem rho_pos (h : ℕ) : 0 < rho h := by
  apply prod_pos
  intro p hp
  rw [sub_pos,one_div]
  exact (inv_lt_one₀ (Nat.cast_pos.mpr (barred_prime _ hp).pos)).mpr
    (Nat.one_lt_cast.mpr (barred_prime _ hp).one_lt)

theorem rough_iff : rough n h ↔ allowed (barred h) n := by
  have ht : log (2*exp (exp h))=log 2+exp h := by
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
  constructor
  · intro hn p hp hd
    obtain ⟨ha,hb⟩ := Nat.mem_primesLE.mp hp
    exact (hn p hd hb.one_lt).not_ge ((log_le_log (Nat.cast_pos.mpr hb.pos)
      ((Nat.le_floor_iff (by positivity)).mp ha)).trans_eq ht)
  intro hn m hm hm'
  obtain ⟨p,hp,hq⟩ := Nat.exists_prime_and_dvd hm'.ne'
  rw [← ht]
  apply log_lt_log (by positivity)
  by_contra! he
  have hi := (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.zero_lt_of_lt hm') hq)).trans he
  exact hn p (Nat.mem_primesLE.mpr ⟨Nat.le_floor hi,hp⟩) (hq.trans hm)

theorem rho_cost (h : ℕ) :
    exp (-harmonicMass (barred h)-9) ≤ rho h := by
  have he := euler_log (P:=barred h) reciprocal_mild (fun _ => barred_prime h)
  rw [prod_inv_distrib] at he
  rw [show -harmonicMass (barred h)-9=-(harmonicMass (barred h)+9) by ring,
    exp_neg,inv_le_comm₀ (exp_pos _) (rho_pos h)]
  exact he

theorem good_sum (ha : ready A h) :
    harmonicMass (goodPrimes A h)=primeSum (2*A)-harmonicMass (barred h) :=
  sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono
    (mul_le_mul_of_nonneg_left ha.2.2 (by norm_num))))

theorem good_prime (hp : p ∈ goodPrimes A h) : Nat.Prime p :=
  (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2

theorem right_sieve (hf : mild f) (ht : ∀ n ∈ F, n ∈ rightBank A h) :
    (∑ n ∈ F, f n) ≤ exp ((∑ p ∈ goodPrimes A h, f p)+9) := by
  apply le_trans _ (euler_log hf (fun _ hp => good_prime hp))
  apply euler_sum hf (fun _ hp => good_prime hp)
  intro n hn
  obtain ⟨ha,hb⟩ := mem_filter.mp (ht _ hn)
  obtain ⟨hc,hd⟩ := mem_Ioc.mp ha
  refine ⟨hc,fun p hp => ?_⟩
  have hq := Nat.dvd_of_mem_primeFactors hp
  exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hc hq).trans hd,
    Nat.prime_of_mem_primeFactors hp⟩,fun he => rough_iff.mp hb p he hq⟩

theorem right_envelope (hf : mild f) (ha : 0<A)
    (ht : ∀ n ∈ F,inside A n ∧ rough n h)
    (hb : exp ((∑ p ∈ goodPrimes A h, f p)+9) ≤ B) :
    envelope F f B := by
  intro G j hg
  apply le_trans _ hb
  apply right_sieve hf
  intro m hm
  obtain ⟨hu,n,hn,hv,_⟩ := hg _ hm
  obtain ⟨hi,hr⟩ := ht _ hn
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hu,
    (Nat.le_of_dvd (inside_pos ha hi) hv).trans (Nat.le_floor hi.2)⟩,rough_dvd hv hr⟩

theorem doubled_upper (ha : 1<A) (hl : 1≤log A) :
    primeSum (2*A) ≤ log (log A)+12 := by
  have he : 1<2*A := by linarith
  have ht := log_mul (x:=2) (y:=A) (by norm_num) (by linarith)
  have hu : 1≤log (2*A) := by linarith [log_nonneg (show (1:ℝ)≤2 by norm_num)]
  have hv := log_le_log (show 0<log (2*A) by linarith)
    (show log (2*A) ≤ 2*log A by linarith [log_two_lt_d9])
  rw [log_mul (x:=2) (y:=log A) (by norm_num) (by linarith)] at hv
  linarith [mertens_upper he hu,log_two_lt_d9]

theorem right_upper (ha : ready A h) :
    exp (harmonicMass (goodPrimes A h)+9) ≤ exp 30*log A*rho h := by
  have hl := log_pos ha.1
  apply le_trans _ (mul_le_mul_of_nonneg_left (rho_cost h) (by positivity))
  rw [good_sum ha,← exp_log hl,← exp_add,← exp_add,exp_le_exp]
  linarith [doubled_upper ha.1 ha.2.1]

/-- Upper bound for the rough marginal, uniform in every sufficiently
large cofactor dyad. -/
theorem right_mass (ha : ready A h) :
    harmonicMass (rightBank A h) ≤ exp 30*log A*rho h :=
  (right_sieve (F:=rightBank A h) reciprocal_mild (fun _ hn => hn)).trans
    (right_upper ha)

end
end ShiftedCofactor
end
