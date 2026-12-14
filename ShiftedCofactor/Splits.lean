module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Disintegration
public import ShiftedCofactor.Rates

/-! # Two descriptions of a fibre after removal -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

variable {D A : ℝ} {q w : Quad} {o i l : Fin 4} {τ υ : Triple}

open Real
variable {η c : ℝ} {S : Finset Quad}

/-- Conditions used by the generating function estimate after removal. -/
def reducedProfile (r η : ℝ) (j s z : ℕ) (w : Quad) :=
  (∀ i, 0<w i) ∧
  level (leftProd w) z ≤ (r+η)*s ∧ level (rightProd w) z ≤ (1+η)*s ∧
  smooth (pickSide j s w).1 z ∧ smooth (pickSide j s w).2 z ∧
  (s=j → order (pickSide j s w).2 ≤ order (pickSide j s w).1+1) ∧
  (s≠j → order (pickSide j s w).1+excess r η*j ≤ (order (pickSide j s w).2:ℝ)+1)

theorem left_dvd (ht : τ ∈ choices o q) : leftProd (peel o q τ) ∣ leftProd q :=
  Nat.mul_dvd_mul (smaller ht _) (smaller ht _)

theorem right_dvd (ht : τ ∈ choices o q) : rightProd (peel o q τ) ∣ rightProd q :=
  Nat.mul_dvd_mul (smaller ht _) (smaller ht _)

theorem smooth_dvd (hd : x ∣ n) (hn : 0 < n) (hs : smooth n z) :
    smooth x z := fun p hp => hs p (Nat.primeFactors_mono hd hn.ne' hp)

theorem smooth_of_le (hn : n ≤ z) : smooth n z := by
  intro p hp
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
    (Nat.mem_primeFactors.mp hp).2.1).trans hn

/-- Each reduced left product belongs to exactly one of two adjacent
layers. This fact prevents a loss of a square root of log log D. -/
theorem left_layer (ht : τ ∈ choices o q) (hp : ∀ i, 0 < q i) :
    order (leftProd (peel o q τ))+1=order (leftProd q) ∨
    order (leftProd (peel o q τ))+2=order (leftProd q) := by
  rw [leftProd,leftProd,order_mul (remains ht hp _) (remains ht hp _),
    order_mul (hp _) (hp _),order_loss ht hp,order_loss ht hp]
  split_ifs <;> omega

theorem retained_profile (ht : τ ∈ choices o q) (hp : ∀ i, 0 < q i)
    (h : profile r η j s z q) : reducedProfile r η j s z (peel o q τ) := by
  obtain ⟨ha,hb,h₁,h₂,h₃,h₄⟩ := h
  have hA : 0 < leftProd q := mul_pos (hp _) (hp _)
  have hB : 0 < rightProd q := mul_pos (hp _) (hp _)
  refine ⟨remains ht hp,(Nat.cast_le.mpr (level_mono (left_dvd ht) hA z)).trans ha,
    (Nat.cast_le.mpr (level_mono (right_dvd ht) hB z)).trans hb,?_,?_,?_,?_⟩
  · unfold pickSide at *
    split_ifs at h₁ ⊢ <;> exact smooth_dvd (smaller ht _) (hp _) h₁
  · unfold pickSide at *
    split_ifs at h₂ ⊢ <;> exact smooth_dvd (smaller ht _) (hp _) h₂
  · intro e
    rw [pickSide,ite_eq_left e]
    have he := h₃ e
    rw [order_loss ht hp,order_loss ht hp] at he
    dsimp
    split_ifs at he <;> omega
  intro e
  rw [pickSide,ite_eq_right e]
  have he := h₄ e
  rw [order_loss ht hp,order_loss ht hp] at he
  dsimp
  split_ifs at he <;> push_cast at he <;> linarith

theorem pick_divides (q : Quad) (j s : ℕ) :
    (pickSide j s q).1 ∣ leftProd q ∧ (pickSide j s q).2 ∣ rightProd q := by
  unfold pickSide leftProd rightProd
  split <;> simp

theorem recover_split (hq : ∀ i, 0 < q i) (hd : leftProd q=leftProd w)
    (hm : rightProd q=rightProd w) (he : pickSide j s q=pickSide j s w) :
    q=w := by
  unfold leftProd at hd
  unfold rightProd at hm
  unfold pickSide at he
  split at he
  · obtain ⟨hx,hy⟩ := Prod.mk.inj he
    rw [← hx] at hd
    rw [← hy] at hm
    have hu := Nat.eq_of_mul_eq_mul_right (hq 1) hd
    have hv := Nat.eq_of_mul_eq_mul_left (hq 2) hm
    funext i
    fin_cases i <;> assumption
  obtain ⟨hu,hv⟩ := Prod.mk.inj he
  rw [← hu] at hd
  rw [← hv] at hm
  have hx := Nat.eq_of_mul_eq_mul_left (hq 0) hd
  have hy := Nat.eq_of_mul_eq_mul_right (hq 3) hm
  funext i
  fin_cases i <;> assumption

end
end ShiftedCofactor
end
