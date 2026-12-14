module

/- Adapted from small-roots-fundamental-units-lean, SmallRoots/GcdTail.lean, by Brice Pouly.
   Apache-2.0, commit 90e1295fb8a3c30fe48192298347568c6b44dc41. See docs/reuse.json. -/

/- Adapted from split-quartic-moments-lean, QuarticMoments/GcdTail.lean, by Brice Pouly.
   Apache-2.0, commit 9c94bd7d785602a849cf9ab56f88b62dda1c8982. See docs/reuse.json. -/

public import ShiftedCofactor.Counting

/-! # A uniform bound for large square divisors -/

open Finset
namespace ShiftedCofactor
public section
variable {α : Type} [DecidableEq α] {H z : ℕ} {S : Finset α}

theorem telescoping_step (B : ℕ) {d : ℕ} (h : 0<d) :
    B/(d+1)^2 + B/(d+1) ≤ B/d := by
  apply (Nat.le_div_iff_mul_le h).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
  let A := B/(d+1)^2
  let C := B/(d+1)
  have he : A*d*(d+1) ≤ B :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ d))).trans
      (by rw [mul_assoc,← sq];exact Nat.div_mul_le_self _ _)
  calc
    _ = A*d*(d+1) + C*(d+1)*d := by dsimp [A,C];ring
    _ ≤ B + B*d := Nat.add_le_add he (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
    _ = _ := by rw [Nat.mul_succ,add_comm]

/-- Summing integer parts of a reciprocal-square bound has no endpoint cost. -/
theorem telescoping (B : ℕ) {z H : ℕ} (hz : 0<z) (hh : z ≤ H) :
    (∑ k ∈ Ico z H, B/(k+1)^2) + B/H ≤ B/z := by
  induction H, hh using Nat.le_induction with
  | base => simp
  | succ H hh ih =>
    rw [sum_Ico_succ_top hh,add_assoc]
    exact (Nat.add_le_add_left (telescoping_step B (hz.trans_le hh)) _).trans ih

theorem cover_square (B : ℕ) (hz : 0<z) (hh : z ≤ H)
    (V : ℕ → Finset α)
    (hs : ∀ a ∈ S, ∃ d, z < d ∧ d ≤ H ∧ a ∈ V d)
    (hv : ∀ d, z < d → d ≤ H → #(V d)*d^2 ≤ B) :
    #S*z ≤ B := by
  have he : S ⊆ (Ico z H).biUnion fun k => V (k+1) := by
    intro a ha
    obtain ⟨d,h₁,h₂,h₃⟩ := hs a ha
    exact mem_biUnion.mpr ⟨d-1,mem_Ico.mpr ⟨by omega,by omega⟩,by rwa [Nat.sub_add_cancel (by omega)]⟩
  apply (Nat.le_div_iff_mul_le hz).mp
  calc
    _ ≤ _ := (card_le_card he).trans card_biUnion_le
    _ ≤ ∑ k ∈ Ico z H, B/(k+1)^2 := by
      refine sum_le_sum fun k hk => (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
      exact hv _ (by omega) (by omega)
    _ ≤ _ := (Nat.le_add_right _ _).trans (telescoping B hz hh)

end
end ShiftedCofactor
