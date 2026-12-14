module

public import ShiftedCofactor.Multiplicity

/-! # A finite transfer estimate with the off-diagonal error retained -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

open Real Filter
open scoped ComplexConjugate Topology
variable {N E J F : Finset ℕ} {Y u : ℕ → ℕ → ℂ} {R : ℝ} {L : ℕ}


variable {b : ℕ → ℝ} {x y : ℕ → ℂ} {ε : ℝ}

/-- Complex inner product with real weights on a finite interval. -/
def pairing (N : Finset ℕ) (b : ℕ → ℝ) (x y : ℕ → ℂ) :=
  ∑ n ∈ N,(b n:ℂ)*x n*conj (y n)

theorem weighted_cauchy (hb : ∀ n ∈ N,0≤b n) (x : ℕ → ℂ) :
    (∑ n ∈ N,b n*‖x n‖)^2 ≤ (∑ n ∈ N,b n)*∑ n ∈ N,b n*‖x n‖^2 := by
  have hh := sum_mul_sq_le_sq_mul_sq N (fun n => √(b n)) (fun n => √(b n)*‖x n‖)
  have hx (n) (h : n ∈ N) : √(b n)*(√(b n)*‖x n‖)=b n*‖x n‖ := by
    rw [← mul_assoc,mul_self_sqrt (hb _ h)]
  have hy (n) (h : n ∈ N) : (√(b n)*‖x n‖)^2=b n*‖x n‖^2 := by
    rw [mul_pow,sq_sqrt (hb _ h)]
  rwa [sum_congr rfl hx,sum_congr rfl (fun n hn => sq_sqrt (hb n hn)),sum_congr rfl hy] at hh

theorem gram_expansion (N J : Finset ℕ) (b : ℕ → ℝ) (x : ℕ → ℕ → ℂ) :
    ((∑ n ∈ N,b n*‖∑ i ∈ J,x i n‖^2:ℝ):ℂ) =
      ∑ i ∈ J,∑ j ∈ J,pairing N b (x i) (x j) := by
  rw [Complex.ofReal_sum]
  apply Eq.trans (b:=∑ n ∈ N,∑ i ∈ J,∑ j ∈ J,(b n:ℂ)*x i n*conj (x j n))
  · apply sum_congr rfl
    intro n _
    rw [Complex.ofReal_mul,Complex.ofReal_pow,← Complex.mul_conj',map_sum,← mul_assoc,mul_sum _ _ (b n:ℂ),
      sum_mul]
    exact sum_congr rfl (fun _ _ => mul_sum ..)
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem gram_majorant (hb : ∀ n ∈ N,0≤b n) (hx : ∀ i ∈ J,boundedTest (u i))
    (he : ∀ i ∈ J,∀ j ∈ J,i≠j → ‖pairing N b (u i) (u j)‖≤ε)
    (hε : 0≤ε) :
    ∑ n ∈ N,b n*‖∑ i ∈ J,u i n‖^2 ≤
      (J.card:ℝ)*((∑ n ∈ N,b n)+J.card*ε) := by
  have hs : 0≤∑ n ∈ N,b n*‖∑ i ∈ J,u i n‖^2 :=
    sum_nonneg (fun _ h => mul_nonneg (hb _ h) (by positivity))
  rw [← abs_of_nonneg hs,← Real.norm_eq_abs,← Complex.norm_real,gram_expansion]
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  apply (norm_sum_le _ _).trans
  rw [← add_sum_erase J _ hi]
  apply add_le_add
  · apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro n hn
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb _ hn),
      Complex.norm_conj,mul_assoc]
    exact mul_le_of_le_one_right (hb _ hn)
      ((mul_le_of_le_one_left (norm_nonneg _) (hx _ hi n)).trans (hx _ hi n))
  apply (sum_le_card_nsmul (J.erase i) _ ε (fun j hj =>
    he _ hi _ (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) hε

/-- Uniform Gram bound on the active allocations, including the
common bounded multiplier and coefficients of Proposition 3.1. -/
theorem allocation_transfer (hb : ∀ n ∈ N,0≤b n) (hx : ∀ i ∈ J,boundedTest (u i))
    (he : ∀ i ∈ J,∀ j ∈ J,i≠j → ‖pairing N b (u i) (u j)‖≤ε)
    (hε : 0≤ε) (hc : boundedTest x) (ht : boundedTest y) :
    ‖∑ n ∈ N,(b n:ℂ)*y n*(∑ i ∈ J,x i*u i n)‖^2 ≤
      (∑ n ∈ N,b n)*((J.card:ℝ)*((∑ n ∈ N,b n)+J.card*ε)) := by
  let v (i n : ℕ) := x i*u i n
  have hv (i) (hi : i ∈ J) : boundedTest (v i) := by
    intro n
    rw [show v i n=x i*u i n from rfl,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc _)).trans (hx _ hi n)
  have hw (i) (hi : i ∈ J) (j) (hj : j ∈ J) (hn : i≠j) :
      ‖pairing N b (v i) (v j)‖ ≤ ε := by
    have hh : pairing N b (v i) (v j)=x i*conj (x j)*pairing N b (u i) (u j) := by
      rw [pairing,pairing,mul_sum]
      exact sum_congr rfl fun _ _ => by simp only [v,map_mul];ring
    rw [hh,norm_mul,norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) (hc _)).trans (hc _))).trans (he _ hi _ hj hn)
  apply le_trans _ ((weighted_cauchy hb (fun n => ∑ i ∈ J,v i n)).trans
    (mul_le_mul_of_nonneg_left (gram_majorant hb hv hw hε) (sum_nonneg hb)))
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n hn
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb _ hn)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hb _ hn) (ht n)) (norm_nonneg _)

end
end ShiftedCofactor
end
