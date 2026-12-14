module

public import ShiftedCofactor.Recovery

/-! # An elementary uniform form of Lemma 6.1 -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

theorem weighted_dyad (hx : 3≤X) (hd : X/2≤D) (hd' : D≤X)
    (ht : 0≤t) (ht' : t≤3/2) (hF : ∀ n ∈ F,inside D n) :
    (∑ n ∈ F, t^order n/(n:ℝ)) ≤ front*exp ((t-1)*log (log X)) := by
  have hx₀ : 1<X := by linarith
  have hl := log_pos hx₀
  have hl' : 1≤log X := (le_log_iff_exp_le (by linarith : 0<X)).mpr (by linarith [exp_one_lt_d9])
  have hd₀ : 1<D := by linarith
  have hh := log_le_log (show 0<X/2 by linarith) hd
  rw [log_div (by linarith) (by norm_num)] at hh
  have hv : log X≤4*log D := by linarith [log_two_lt_d9]
  let f := tilt t ⌊2*X⌋₊
  have hf : mild f := tilt_mild ht ht' _
  have hw : envelope F f (exp (27+t*log (log X))) := by
    intro G j hG
    let P := ⌊2*X⌋₊.primesLE
    have hp (p) (h : p ∈ P) := (Nat.mem_primesLE.mp h).2
    have he (p) (h : p ∈ P) : f p=t*(1/(p:ℝ)) := by
      unfold f
      rw [tilt_prime (hp _ h),ite_eq_left (Nat.mem_primesLE.mp h).1]
      ring
    have hs (m) (h : m ∈ G) : 0<m ∧ m.primeFactors ⊆ P := by
      obtain ⟨hm,n,hn,hv,_⟩ := hG _ h
      have hi := inside_pos (zero_lt_one.trans hd₀) (hF n hn)
      have hu := Nat.le_floor ((hF _ hn).2.trans (by linarith : 2*D≤2*X))
      exact ⟨hm,fun p h => Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hm
        (Nat.dvd_of_mem_primeFactors h)).trans ((Nat.le_of_dvd hi hv).trans hu),
          Nat.prime_of_mem_primeFactors h⟩⟩
    apply ((euler_sum hf hp hs).trans (euler_log hf hp)).trans
    rw [sum_congr rfl he,← mul_sum,exp_le_exp]
    change t*primeSum (2*X)+9 ≤ _
    linarith [mul_le_mul_of_nonneg_left (doubled_upper hx₀ hl') ht]
  have hm := mean_bound (zero_lt_one.trans hd₀) hF hf (exp_pos _).le hw
  have hs : (∑ n ∈ F, t^order n/(n:ℝ)) = ∑ n ∈ F,f n := by
    apply sum_congr rfl
    intro n h
    unfold f
    rw [tilt_apply,level_all (Nat.le_floor ((hF _ h).2.trans (by linarith : 2*D≤2*X)))]
  have hp := charge_pos
  rw [hs,sub_mul,one_mul,exp_sub,exp_log hl,← mul_div_assoc,le_div_iff₀ hl]
  have he := mul_le_mul_of_nonneg_left hv (sum_nonneg (s:=F) (fun n _ => hf.1 n))
  rw [exp_add] at hm
  unfold front
  have ht₀ := mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by norm_num : (27:ℝ)≤60))
    (mul_pos hp (exp_pos (t*log (log X)))).le
  linarith only [he,hm,ht₀,show 0<charge*exp (t*log (log X))*exp 60 by positivity]

/-- Lemma 6.1 with one absolute constant for the larger range
0 ≤ t ≤ 3/2. The upper endpoint may be included. -/
theorem weighted_count (hx : 3≤X) (ht : 0≤t) (ht' : t≤3/2)
    (hF : ∀ n ∈ F, X/2<n ∧ (n:ℝ) ≤ 2*X) :
    (∑ n ∈ F, t^order n/(n:ℝ)) ≤ 2*front*(log X)^(t-1) := by
  let G := {n ∈ F | (↑(n:ℕ):ℝ)≤X}
  let H := {n ∈ F | ¬(↑(n:ℕ):ℝ)≤X}
  have hg (n) (h : n ∈ G) : inside (X/2) n := by
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact ⟨(hF n ha).1,by linarith⟩
  have hh (n) (h : n ∈ H) : inside X n := by
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact ⟨lt_of_not_ge hb,(hF n ha).2⟩
  have he := weighted_dyad hx (by linarith : X/2≤X) le_rfl ht ht' hh
  have hf := weighted_dyad hx le_rfl (by linarith : X/2≤X) ht ht' hg
  rw [rpow_def_of_pos (log_pos (show 1<X by linarith)),mul_comm (log (log X))]
  rw [← sum_filter_add_sum_filter_not F (fun n => (↑(n:ℕ):ℝ)≤X)]
  unfold G H at *
  linarith

end
end ShiftedCofactor
end
