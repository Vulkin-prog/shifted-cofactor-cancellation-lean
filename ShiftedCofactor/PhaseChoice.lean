module

public import ShiftedCofactor.Moments

/-! # One deterministic choice of phases works on all rows -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

open Real Filter
open scoped ComplexConjugate Topology
variable {N E J F : Finset ℕ} {Y u : ℕ → ℕ → ℂ} {R : ℝ} {L : ℕ}


/-- Deterministic simultaneous form of the fourth-moment inequality. -/
theorem choose_phases (N J : Finset ℕ) (u : ℕ → ℕ → ℂ) :
    ∃ z : ℕ → ℂ, (∀ j,‖z j‖=1) ∧
    ∑ n ∈ N, √(∑ j ∈ J, ‖u n j‖^2) ≤
      √2 * ∑ n ∈ N, ‖∑ j ∈ J,z j*u n j‖ := by
  let w (n : ℕ) (j : J) := u n j
  let z (φ : J → Fin 4) (j : ℕ) := if h : j ∈ J then tone (φ ⟨j,h⟩) else 1
  have hs (n : ℕ) :
      ∑ _φ : J → Fin 4, √(∑ j ∈ J, ‖u n j‖^2) ≤
      ∑ φ : J → Fin 4, √2*‖∑ j ∈ J,z φ j*u n j‖ := by
    rw [sum_const,nsmul_eq_mul,card_univ,← mul_sum]
    rw [← sum_attach J (fun j => ‖u n j‖^2),← univ_eq_attach]
    apply (phase_mean (w n) univ).trans_eq
    congr 1
    apply sum_congr rfl
    intro φ _
    rw [← sum_attach J (fun j => z φ j*u n j),← univ_eq_attach]
    congr 1
    apply sum_congr rfl
    intro j _
    simp [w,z,j.property]
  have ht := sum_le_sum (s:=N) (fun n _ => hs n)
  rw [sum_comm,sum_comm (s:=N)] at ht
  obtain ⟨φ,_,hh⟩ := exists_le_of_sum_le univ_nonempty ht
  refine ⟨z φ,fun j => ?_,?_⟩
  · unfold z
    split
    · apply tone_unit
    simp
  rwa [← mul_sum] at hh

/-- Upper bound for the norm of a complex matrix tested against
independent divisor coefficients and product tests. -/
def cutBound (N E : Finset ℕ) (Y : ℕ → ℕ → ℂ) (R : ℝ) :=
  ∀ a T : ℕ → ℂ, boundedTest a → boundedTest T →
    ‖∑ n ∈ N,(∑ d ∈ E,a d*Y n d)*T n‖ ≤ R

theorem dual_rows (hc : cutBound N E Y R) {a : ℕ → ℂ} (ha : boundedTest a) :
    ∑ n ∈ N, ‖∑ d ∈ E,a d*Y n d‖ ≤ R := by
  let y (n : ℕ) := ∑ d ∈ E,a d*Y n d
  let T (n : ℕ) := conj (y n)/(‖y n‖:ℂ)
  have ht : boundedTest T := by
    intro n
    unfold T
    rw [norm_div,Complex.norm_conj,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    by_cases h : ‖y n‖=0
    · simp [h]
    rw [div_self h]
  have he (n : ℕ) : y n*T n = (‖y n‖:ℂ) := by
    by_cases h : y n=0
    · simp [h]
    unfold T
    rw [← mul_div_assoc,Complex.mul_conj',sq,mul_div_cancel_right₀]
    exact_mod_cast (norm_ne_zero_iff.mpr h)
  have hh := hc a T ha ht
  change ‖∑ n ∈ N, y n*T n‖≤R at hh
  simp_rw [he] at hh
  rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)] at hh
  exact hh

/-- The matrix norm bounds the average row Euclidean norm. -/
theorem row_energy (hc : cutBound N E Y R) :
    ∑ n ∈ N, √(∑ d ∈ E, ‖Y n d‖^2) ≤ √2*R := by
  obtain ⟨z,hz,hh⟩ := choose_phases N E Y
  exact hh.trans (mul_le_mul_of_nonneg_left
    (dual_rows hc (a:=z) (fun n => (hz n).le)) (by positivity))

end
end ShiftedCofactor
end
