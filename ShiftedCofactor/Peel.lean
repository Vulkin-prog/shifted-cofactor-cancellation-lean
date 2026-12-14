module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Path

/-! # Prime removal on three different factors -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

variable {D A : ℝ} {q w : Quad} {o i l : Fin 4} {τ υ : Triple}

open Real

/-- Weight summed over the three removal choices, before the change of variables. -/
def logs (τ : Triple) := log τ.1 * log τ.2.1 * log τ.2.2

theorem chosen (ht : τ ∈ choices o q) (a : Fin 3) :
    readPrime τ a ∈ (q (walk o a)).primeFactors := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp ht
  obtain ⟨h₂,h₃⟩ := mem_product.mp h₂
  fin_cases a
  · exact h₁
  · exact h₂
  exact h₃

theorem factors (ht : τ ∈ choices o q) (i : Fin 4) :
    factor o τ i=1 ∨ (factor o τ i).Prime ∧ factor o τ i ∣ q i := by
  by_cases h : i=o
  · simp [h,at_root]
  rw [walk_all] at h
  push Not at h
  obtain ⟨a,rfl⟩ := h
  rw [at_vertex]
  have hh := Nat.mem_primeFactors.mp (chosen ht a)
  exact Or.inr ⟨hh.1,hh.2.1⟩

theorem restored (ht : τ ∈ choices o q) : restore o (peel o q τ) τ=q := by
  funext i
  rw [restore,peel,Nat.div_mul_cancel]
  rcases factors ht i with h|h
  · simp [h]
  exact h.2

theorem smaller (ht : τ ∈ choices o q) (i : Fin 4) : peel o q τ i ∣ q i :=
  ⟨factor o τ i, (congrFun (restored ht) i).symm⟩

theorem remains (ht : τ ∈ choices o q) (hp : ∀ i, 0 < q i) (i : Fin 4) :
    0 < peel o q τ i := Nat.pos_of_dvd_of_pos (smaller ht i) (hp i)

theorem order_loss (ht : τ ∈ choices o q) (hp : ∀ i, 0 < q i) (i : Fin 4) :
    order (q i) = order (peel o q τ i) + if i=o then 0 else 1 := by
  by_cases h : i=o
  · simp [h,peel,at_root]
  have hh : (factor o τ i).Prime := by
    rw [walk_all] at h
    push Not at h
    obtain ⟨a,rfl⟩ := h
    rw [at_vertex]
    exact Nat.prime_of_mem_primeFactors (chosen ht a)
  conv_lhs => rw [← restored ht]
  rw [restore,order_mul (remains ht hp i) hh.pos,order_prime hh,ite_eq_right h]

/-- The change of variables preserves the exact weighted term. -/
theorem reweight (ht : τ ∈ choices o q) :
    mass q * logs τ=mass (peel o q τ)*tripleWeight τ := by
  have he := cost_product o (peel o q τ) τ
  rw [restored ht] at he
  unfold mass tripleWeight weight logs
  rw [← Nat.cast_mul,he,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Prime weights supply the necessary logarithmic volume without
choosing a distinguished largest prime. -/
theorem lower_choices (hp : ∀ i, 0 < q i) (hc : ∀ i, capped (q i) h)
    (o : Fin 4) : logSizes o q ≤ (h:ℝ)^3 * ∑ τ ∈ choices o q, logs τ := by
  have ht (i : Fin 4) := log_supply (hp i) (hc i)
  unfold logSizes
  apply le_trans (mul_le_mul (mul_le_mul (ht _) (ht _) (log_natCast_nonneg _)
    ((log_natCast_nonneg _).trans (ht _))) (ht _) (log_natCast_nonneg _)
    (mul_nonneg ((log_natCast_nonneg _).trans (ht _))
      ((log_natCast_nonneg _).trans (ht _))))
  unfold choices
  simp only [sum_product,logs,← mul_sum,← sum_mul]
  exact le_of_eq (by ring)

end
end ShiftedCofactor
end
