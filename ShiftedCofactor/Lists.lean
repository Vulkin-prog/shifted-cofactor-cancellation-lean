module

public import ShiftedCofactor.Posterior

/-! # List information over a countable observation -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

open Real Filter
open scoped ComplexConjugate Topology
variable {N E J F : Finset ℕ} {Y u : ℕ → ℕ → ℂ} {R : ℝ} {L : ℕ}

variable {p : ℕ → ℝ} {s m : ℕ} {α δ : ℝ}


variable {B A : ℕ → Finset ℕ} {q : ℕ → ℝ} {r : ℕ → ℕ → ℝ} {I P : ℝ}

/-- Each index codes a possible pair of observations (product, message).
The three sums are the prior success rate, actual success and information.
The bound even holds without requiring that posteriors average to a
uniform distribution, with information then measured from uniformity. -/
def listExperiment (B A : ℕ → Finset ℕ) (q : ℕ → ℝ) (r : ℕ → ℕ → ℝ)
    (s : ℕ) (δ P I : ℝ) :=
  (∀ k,0≤q k ∧ posterior (B k) (r k) ∧ A k ⊆ B k ∧ (A k).card≤s) ∧
  HasSum q 1 ∧ HasSum (fun k => q k*listRate (B k) s) δ ∧
  HasSum (fun k => q k*(∑ i ∈ A k,r k i)) P ∧
  HasSum (fun k => q k*information (B k) (r k)) I

/-- All exponential tilts, before specializing the list inequality. -/
theorem list_variational (he : listExperiment B A q r s δ P I)
    (ha : 1≤α) (hd : 0<δ) :
    P*log α ≤ I+log (1+(α-1)*δ) := by
  obtain ⟨hk,hq,hδ,hP,hI⟩ := he
  let c := 1+(α-1)*δ
  have hc : 0<c := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sub_nonneg.mpr ha) hd.le)
  have hu := ((hq.add (hδ.mul_left (α-1))).div_const c).sub hq
  have hv := (hP.mul_right (log α)).sub (hq.mul_right (log c))
  have hh : P*log α-1*log c ≤ I+((1+(α-1)*δ)/c-1) := by
    refine hasSum_le ?_ hv (hI.add hu)
    intro k
    obtain ⟨hx,hp,hs,hl⟩ := hk k
    have he := mul_le_mul_of_nonneg_left (variational_list hp hs hl ha hd) hx
    change q k*((∑ i ∈ A k,r k i)*log α-log c) ≤
      q k*(information (B k) (r k)+((1+(α-1)*listRate (B k) s)/c-1)) at he
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he]
  rw [show 1+(α-1)*δ=c from rfl,div_self hc.ne'] at hh
  change _≤I+log c
  linarith

/-- Corollary 4.2 with a smaller remainder than log 2. -/
theorem list_information (he : listExperiment B A q r s δ P I)
    (hd : 0<δ) (hd' : δ≤1) :
    P*log (1/δ) ≤ I+log (2-δ) ∧ P*log (1/δ) ≤ I+log 2 := by
  have ht := list_variational he ((one_le_div hd).mpr hd') hd
  rw [show 1+(1/δ-1)*δ=2-δ by field_simp;ring] at ht
  exact ⟨ht,ht.trans (add_le_add_right (log_le_log (by linarith) (by linarith)) _)⟩

/-- Countable observations, every positive-mass list guaranteed correct. -/
theorem guaranteed_information (he : listExperiment B A q r s δ P I)
    (hh : ∀ k,0<q k → (∑ i ∈ A k,r k i)=1) {C : ℝ}
    (hc : HasSum (fun k => q k*log (((B k).card:ℝ)/(min s (B k).card:ℕ))) C) :
    C≤I := by
  obtain ⟨hk,_,_,_,hi⟩ := he
  refine hasSum_le ?_ hc hi
  intro k
  obtain ⟨hx,hp,hs,hl⟩ := hk k
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (certain_list hp hs hl (hh k h)) h.le

end
end ShiftedCofactor
end
