module

public import ShiftedCofactor.Balanced

/-! # Small fibres and lists from the norm of a sign matrix -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

open Real Filter
open scoped ComplexConjugate Topology
variable {N E J F : Finset ℕ} {Y u : ℕ → ℕ → ℂ} {R : ℝ} {L : ℕ}

variable {p : ℕ → ℝ} {s m : ℕ} {α δ : ℝ}


variable {B : ℕ → Finset ℕ} {w : ℕ → ℝ}

/-- A matrix of constant absolute value w(n) on each fibre B(n).
For the product experiment, B(n) consists of admissible divisors,
E contains all divisors in the layer, and w(n) is 1/(nHW). -/
def uniformFibres (N E : Finset ℕ) (Y : ℕ → ℕ → ℂ)
    (B : ℕ → Finset ℕ) (w : ℕ → ℝ) :=
  ∀ n ∈ N, B n ⊆ E ∧ 0≤w n ∧
    ∀ d ∈ B n, ‖Y n d‖=w n

theorem sub_energy (hc : cutBound N E Y R) (hs : ∀ n ∈ N,B n ⊆ E) :
    ∑ n ∈ N, √(∑ d ∈ B n, ‖Y n d‖^2) ≤ √2*R := by
  apply le_trans _ (row_energy hc)
  exact sum_le_sum fun n hn => sqrt_le_sqrt
    (sum_le_sum_of_subset_of_nonneg (hs n hn) (fun _ _ _ => by positivity))

/-- The reciprocal square root moment from Corollary 4.2. -/
theorem inverse_moment (hc : cutBound N E Y R) (hu : uniformFibres N E Y B w) :
    ∑ n ∈ N,w n*√(B n).card ≤ √2*R := by
  apply le_trans _ (sub_energy hc (B:=B) (fun n hn => (hu n hn).1))
  apply sum_le_sum
  intro n hn
  obtain ⟨_,hw,he⟩ := hu n hn
  rw [sum_congr rfl (g:=fun _ => (w n)^2) (fun j hj => congrArg (·^2) (he j hj)),
    sum_const,nsmul_eq_mul,sqrt_mul (by positivity),sqrt_sq hw,mul_comm]

/-- Both the small-fibre probability and the optimal success of a list
before side information tend to zero with the unassisted norm. -/
theorem multiplicity (hc : cutBound N E Y R) (hu : uniformFibres N E Y B w) (s : ℕ) :
    (∑ n ∈ N with (B n).card≤s,w n*(B n).card) ≤
      (∑ n ∈ N,w n*(min s (B n).card:ℕ)) ∧
    (∑ n ∈ N,w n*(min s (B n).card:ℕ)) ≤ √(2*s)*R := by
  constructor
  · rw [sum_filter]
    apply sum_le_sum
    intro n hn
    split
    · next h => rw [min_eq_right h]
    exact mul_nonneg (hu n hn).2.1 (by positivity)
  obtain ⟨F,hF⟩ := Classical.axiomOfChoice (fun n => exists_subset_card_eq
    (s:=B n) (min_le_right s (B n).card))
  have hs (n) (hn : n ∈ N) := (hF n).1.trans (hu n hn).1
  have ht (n) (_ : n ∈ N) := (hF n).2.trans_le (min_le_left _ _)
  apply le_trans _ (kept ht (sub_energy hc hs))
  apply sum_le_sum
  intro n hn
  rw [sum_congr rfl (g:=fun _ => w n) (fun j hj => (hu n hn).2.2 j ((hF n).1 hj)),
    sum_const,nsmul_eq_mul,(hF n).2,mul_comm]

end
end ShiftedCofactor
end
