module

public import ShiftedCofactor.Gram

/-! # The exact first moment on logarithmic size space -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

open Real Filter
open scoped ComplexConjugate Topology
variable {N E J F : Finset ℕ} {Y u : ℕ → ℕ → ℂ} {R : ℝ} {L : ℕ}


open MeasureTheory
open scoped ENNReal

/-- A pair (u,v) contributes along its entire half-open log interval. -/
def places (p : ℕ × ℕ) :=
  Set.Ico (log p.1-log (1+1)) (log p.1)

/-- Allocation count in cell (w,j) at log size x. For positive pairs,
w=uv and j=Ω(u), so the sum is exactly the number of active divisors. -/
def allocation (T : Set (ℕ × ℕ)) (g : ℕ × ℕ) (x : ℝ) :=
  ∑' p : ℕ × ℕ, if (p.1*p.2,order p.1)=g ∧ p ∈ T then
    (places p).indicator (fun _ => (1:ℝ≥0∞)) x else 0

theorem split_cells (T : Set (ℕ × ℕ)) (W : ℕ × ℕ → ℝ≥0∞) (x : ℝ) :
    (∑' g,W g*allocation T g x) =
      ∑' p : ℕ × ℕ, if p ∈ T then
        (places p).indicator (fun _ => W (p.1*p.2,order p.1)) x else 0 := by
  simp only [allocation,← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  apply tsum_congr
  intro p
  rw [tsum_eq_single (p.1*p.2,order p.1)]
  · by_cases h : p ∈ T
    · simp [h,Set.indicator]
    simp [h]
  intro g hg
  simp [Ne.symm hg]

/-- Proposition 3.1, the complete first moment. The weights may be
arbitrary nonnegative functions of (product, order). Tonelli permits
an arbitrary countable set of allocations with no truncation. -/
theorem allocation_moment (T : Set (ℕ × ℕ)) (W : ℕ × ℕ → ℝ≥0∞) :
    (∫⁻ x : ℝ, ∑' g,W g*allocation T g x) =
      ENNReal.ofReal (log 2) * ∑' p : ℕ × ℕ, if p ∈ T then W (p.1*p.2,order p.1) else 0 := by
  simp_rw [split_cells]
  rw [lintegral_tsum,← ENNReal.tsum_mul_left]
  · apply tsum_congr
    intro p
    by_cases h : p ∈ T
    · simp only [h,↓reduceIte,places,lintegral_indicator_const measurableSet_Ico,
        volume_Ico,sub_sub_cancel,one_add_one_eq_two,mul_comm]
    simp [h]
  intro p
  by_cases h : p ∈ T
  · simp only [h,↓reduceIte,places]
    exact (measurable_const.indicator measurableSet_Ico).aemeasurable
  simp [h]

end
end ShiftedCofactor
end
