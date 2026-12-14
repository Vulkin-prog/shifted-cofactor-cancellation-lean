module

public import ShiftedCofactor.Allocation

/-! # A fourth-moment alternative and a geometric gain at equality -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

open Real Filter
open scoped ComplexConjugate Topology
variable {N E J F : Finset ℕ} {Y u : ℕ → ℕ → ℂ} {R : ℝ} {L : ℕ}


theorem quartic_lower (x : ℝ) :
    -16*x^4+177*x^2+196*x-60 ≤ if 1/4<x then 1696 else 0 := by
  have hid : -16*x^4+177*x^2+196*x-60=(4*x-1)*(15-4*x)*(x+2)^2 := by ring
  rw [hid]
  split
  · next h =>
    by_cases hx : x≤15/4
    · have h₁ : (4*x-1)*(15-4*x)≤49 := by nlinarith [sq_nonneg (4*x-8)]
      have h₂ : (x+2)^2≤34 := by nlinarith
      exact (mul_le_mul h₁ h₂ (sq_nonneg _) (by norm_num)).trans (by norm_num)
    have hn : (4*x-1)*(15-4*x)≤0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    exact (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _)).trans (by norm_num)
  next h =>
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (sq_nonneg _)

/-- A centred standardized block with fourth moment at most four
has a right tail of probability at least 1/32 beyond 1/4. -/
theorem block_probability (S : Finset ℕ) (p x : ℕ → ℝ)
    (hp : ∀ i ∈ S,0≤p i) (ht : ∑ i ∈ S,p i=1)
    (hm : ∑ i ∈ S,p i*x i=0) (hv : ∑ i ∈ S,p i*(x i)^2=1)
    (hk : ∑ i ∈ S,p i*(x i)^4≤4) :
    1/32 ≤ ∑ i ∈ S with 1/4<x i,p i := by
  have he (i) (hi : i ∈ S) :
      -16*(p i*(x i)^4)+177*(p i*(x i)^2)+196*(p i*x i)-60*p i ≤
        (if 1/4<x i then p i else 0)*1696 := by
    have hh := mul_le_mul_of_nonneg_left (quartic_lower (x i)) (hp i hi)
    split
    · next h => rw [ite_eq_left h] at hh;linarith
    next h => rw [ite_eq_right h] at hh;linarith
  have hh := sum_le_sum he
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,
    ← sum_mul,ht,hm,hv,← sum_filter] at hh
  linarith

/-- At the critical ratio, summing over every order on the good
support costs only the geometric factor 1/(1-r). -/
theorem support_price (S : Finset ℕ) {r B : ℝ} (hr : 0≤r) (hr' : r<1)
    (hb : 0≤B) (hs : ∀ j ∈ S,r^j≤B) :
    ∑ j ∈ S,r^j ≤ B/(1-r) := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]
    exact div_nonneg hb (by linarith)
  let j := S.min' h
  have hm (i) (hi : i ∈ S) : j ≤ i := min'_le S i hi
  have hi : Set.InjOn (fun i => i-j) S := by
    intro i hi k hk he
    change i-j=k-j at he
    have := hm _ hi
    have := hm _ hk
    omega
  have he := hasSum_geometric_of_lt_one hr hr'
  have ht := (he.summable.sum_le_tsum (S.image fun i => i-j)
    (fun _ _ => by positivity)).trans_eq he.tsum_eq
  rw [sum_image hi] at ht
  rw [div_eq_mul_inv]
  apply le_trans _ (mul_le_mul (hs j (min'_mem S h)) ht
    (sum_nonneg fun _ _ => by positivity) hb)
  rw [mul_sum]
  exact sum_le_sum fun i h => by rw [← pow_add,Nat.add_sub_of_le (hm i h)]

/-- Fourth moments accumulate with coefficient three in the variance
squared, up to the individual fourth-moment contributions. -/
theorem kurtosis (V K v w : ℕ → ℝ)
    (hv : V 0=0) (hk : K 0=0)
    (hs : ∀ i,V (i+1)=V i+v i)
    (ht : ∀ i,K (i+1)=K i+6*V i*v i+w i) (n : ℕ) :
    K n≤3*V n^2+∑ i ∈ range n,w i := by
  induction n with
  | zero => simp [hv,hk]
  | succ n ih =>
    rw [ht,hs,sum_range_succ]
    nlinarith [sq_nonneg (v n)]

end
end ShiftedCofactor
end
