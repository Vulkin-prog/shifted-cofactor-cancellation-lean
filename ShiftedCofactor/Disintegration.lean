module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Peel

/-! # Total weight of an exchange class with its endpoints fixed -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

variable {D A : ℝ} {q w : Quad} {o i l : Fin 4} {τ υ : Triple}

open Real
variable {S : Finset Quad}

/-- For a given reduced quadruple, primes alone specify the original data. -/
theorem fibre_price (hl : ∀ q ∈ S, legal D A q) (o : Fin 4) (w : Quad) :
    (∑ z ∈ cuts o S with peel o z.1 z.2=w, tripleWeight z.2) ≤ charge^3 := by
  let F := {z ∈ cuts o S | peel o z.1 z.2=w}
  have hf (z) (hz : z ∈ F) :
      z.1 ∈ S ∧ z.2 ∈ choices o z.1 ∧ restore o w z.2=z.1 := by
    obtain ⟨hc,he⟩ := mem_filter.mp hz
    obtain ⟨hu,hv⟩ := mem_sigma.mp hc
    exact ⟨hu,hv,by rw [← he,restored hv]⟩
  have hi : Set.InjOn (fun z : Σ _ : Quad, Triple => z.2) ↑F := by
    intro a ha b hb h
    have he : a.1=b.1 := (hf a ha).2.2.symm.trans
      ((congrArg (restore o w) h).trans (hf b hb).2.2)
    exact Sigma.ext he (heq_of_eq h)
  rw [← sum_image (f:=tripleWeight) hi]
  apply tree_bound (q:=w) (o:=o) (D:=D) (A:=A)
  · intro τ hτ j
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hτ
    exact Nat.prime_of_mem_primeFactors (chosen (hf z hz).2.1 j)
  intro τ hτ
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hτ
  rw [(hf z hz).2.2]
  exact hl _ (hf z hz).1

theorem cut_bound (hl : ∀ q ∈ S, legal D A q) (o : Fin 4) :
    (∑ q ∈ S, ∑ τ ∈ choices o q, mass q*logs τ) ≤
      (∑ q ∈ reduced o S, mass q)*charge^3 := by
  let f := fun z : Σ _ : Quad, Triple => peel o z.1 z.2
  have ht : ∀ z ∈ cuts o S, f z ∈ reduced o S := fun _ h => mem_image_of_mem _ h
  have he : (∑ q ∈ S, ∑ τ ∈ choices o q, mass q*logs τ) =
      ∑ z ∈ cuts o S, mass z.1*logs z.2 := by
    rw [cuts,sum_sigma]
  rw [he,← sum_fiberwise_of_maps_to ht,sum_mul]
  apply sum_le_sum
  intro w _
  apply le_trans _ (mul_le_mul_of_nonneg_left (fibre_price hl o w) (mass_nonneg _))
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro z hz
  obtain ⟨hz',hw⟩ := mem_filter.mp hz
  rw [reweight (mem_sigma.mp hz').2,← hw]

/-- Remove three primes from a legal exchange while keeping the three
size constraints. B is any common lower bound for the product of the
three log sizes. -/
theorem peel_bound (hl : ∀ q ∈ S, legal D A q)
    (hc : ∀ q ∈ S, ∀ i, capped (q i) h)
    (hs : ∀ q ∈ S, X ≤ logSizes o q) :
    X*(∑ q ∈ S, mass q) ≤ (h:ℝ)^3*((∑ q ∈ reduced o S, mass q)*charge^3) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (cut_bound hl o) (by positivity))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro q hq
  rw [← mul_sum,mul_comm X,mul_left_comm ((h:ℝ)^3)]
  exact mul_le_mul_of_nonneg_left
    ((hs q hq).trans (lower_choices (hl q hq).1 (hc q hq) o)) (mass_nonneg _)

end
end ShiftedCofactor
end
