module

public import ShiftedCofactor.Disclosure

/-! # Information cost of a divisor message without discarding any symbol -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

open Real Filter
open scoped ComplexConjugate Topology
variable {N E J F : Finset ℕ} {Y u : ℕ → ℕ → ℂ} {R : ℝ} {L : ℕ}

variable {K w p : ℕ → ℕ → ℝ} {a : ℕ → ℂ} {T : ℕ → ℕ → ℂ} {F₀ : ℕ → Finset ℕ}
variable {H t : ℝ}


/-- Entropy bound for a countable conditional law. Nonnegative contributions
are tested on every finite truncation, so infinity cannot be mistaken for zero. -/
def entropyBound (N E : Finset ℕ) (w K : ℕ → ℕ → ℝ) (H : ℝ) :=
  ∀ J : Finset ℕ, ∑ n ∈ N, ∑ j ∈ J,
    joint E w K n j*log ((∑ d ∈ E,w n d)/joint E w K n j) ≤ H

theorem tangent_entropy {x p b : ℝ} (hx : 0≤x) (hp : x≤p) (hb : p≤b) (ht : 0<t) :
    2*(1+log t)*x ≤ p*log (b/p)+2*t*(x*√(p/b)) := by
  rcases (hx.trans hp).eq_or_lt with h|h
  · have he : x=0 := by linarith
    simp [he,← h]
  have h' := h.trans_le hb
  have hv := log_le_sub_one_of_pos (show 0<t*√(p/b) by positivity)
  rw [log_mul ht.ne' (by positivity),log_sqrt (by positivity),log_div h.ne' h'.ne'] at hv
  have hw := log_nonneg ((one_le_div h).mpr hb)
  rw [log_div h'.ne' h.ne'] at hw ⊢
  linarith [mul_le_mul_of_nonneg_right hv hx,mul_le_mul_of_nonneg_right hp hw]

theorem row_entropy {u p : ℕ → ℝ} {b : ℝ} (hx : ∀ i,0≤u i)
    (hp : ∀ i,u i≤p i) (hb : HasSum p b) (ht : 0<t) (J : Finset ℕ) :
    2*(1+log t)*(∑ j ∈ J,u j) ≤
      (∑ j ∈ J,p j*log (b/p j))+2*t*√(∑ j ∈ J,u j^2) := by
  have hn (i) := (hx i).trans (hp i)
  have hs (F : Finset ℕ) :=
    (hb.summable.sum_le_tsum F (fun j _ => hn j)).trans_eq hb.tsum_eq
  have hh (j : ℕ) : p j≤b := by simpa using hs {j}
  have he := sum_le_sum (s:=J) (fun j _ => tangent_entropy (hx j) (hp j) (hh j) ht)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at he
  apply he.trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hz : 0≤b := (hn 0).trans (hh _)
  have hy : ∑ j ∈ J,(√(p j/b))^2 ≤ 1 := by
    simp_rw [sq_sqrt (div_nonneg (hn _) hz)]
    rw [← sum_div]
    rcases hz.eq_or_lt with h|h
    · simp [← h]
    exact (div_le_one h).mpr (hs J)
  exact le_sqrt_of_sq_le ((sum_mul_sq_le_sq_mul_sq J u (fun j => √(p j/b))).trans
    (mul_le_of_le_one_right (sum_nonneg fun _ _ => by positivity) hy))

theorem truncated_entropy (hc : cutBound N E Y R) (hw : dominated N E Y w)
    (hk : channel E K) (ha : boundedTest a) (hh : entropyBound N E w K H) (ht : 0<t)
    (J : Finset ℕ) :
    2*(1+log t)*(∑ n ∈ N,∑ j ∈ J, ‖report E Y K a n j‖) ≤ H+2*t*(√2*R) := by
  have he := sum_le_sum (s:=N) (fun n hn => row_entropy (fun _ => norm_nonneg _)
    (dominated_report hw hk ha hn) (joint_sum hk w n) ht J)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at he
  exact he.trans (add_le_add (hh J) (mul_le_mul_of_nonneg_left
    (report_energy hc hk ha (fun _ => J)) (by positivity)))

/-- A variational cost for prediction. No fixed list length and no
tail estimate on the message alphabet are needed. -/
theorem message_entropy (hc : cutBound N E Y R) (hw : dominated N E Y w)
    (hk : channel E K) (ha : boundedTest a) (hh : entropyBound N E w K H) (ht : 0<t) :
    2*(1+log t)*messageValue N E Y K a ≤ H+2*t*(√2*R) := by
  have hv := tendsto_finsetSum (f:=fun n (J : Finset ℕ) =>
    ∑ j ∈ J,‖report E Y K a n j‖)
    (a:=fun n => ∑' j,‖report E Y K a n j‖) (x:=atTop) N
    (fun _ hn => (summable_report hw hk ha hn).hasSum)
  exact le_of_tendsto (hv.const_mul _) (Eventually.of_forall
    (fun J => truncated_entropy hc hw hk ha hh ht J))

/-- Optimized bound. To retain a fixed nonzero predictive value,
conditional entropy must grow at least logarithmically in inverse norm. -/
theorem message_cost (hc : cutBound N E Y R) (hw : dominated N E Y w)
    (hk : channel E K) (ha : boundedTest a) (hh : entropyBound N E w K H) (hr : 0<R) :
    2*messageValue N E Y K a*log (messageValue N E Y K a/(√2*R)) ≤ H := by
  let M := messageValue N E Y K a
  have hM : 0≤M := sum_nonneg fun _ _ => tsum_nonneg (fun _ => norm_nonneg _)
  rcases hM.eq_or_lt with h|h
  · have h₀ : 0≤H := by simpa using hh ∅
    change 2*M*log (M/_) ≤ H
    simpa only [← h,mul_zero,zero_mul] using h₀
  have he := message_entropy hc hw hk ha hh (show 0<M/(√2*R) by positivity)
  rw [mul_assoc 2 (M/_),div_mul_cancel₀ _ (by positivity)] at he
  unfold M at *
  linarith

end
end ShiftedCofactor
end
