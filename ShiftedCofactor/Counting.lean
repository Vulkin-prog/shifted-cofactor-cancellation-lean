module

/- Adapted from split-quartic-moments-lean, QuarticMoments/Counting.lean, by Brice Pouly.
   Apache-2.0, commit 9c94bd7d785602a849cf9ab56f88b62dda1c8982. See docs/reuse.json. -/

public import ShiftedCofactor.PrimeSums
import Mathlib.Tactic.GCongr

/-! # Finite counting by images, fibres and positive dyadic sizes -/

open Finset
namespace ShiftedCofactor
public section
variable {α β : Type} {S : Finset α} {T : Finset β} {A B : ℕ}

theorem count_image (f : α → β) (hm : ∀ a ∈ S, f a ∈ T)
    (hi : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a=b) (ht : #T ≤ B) : #S ≤ B :=
  (card_le_card_of_injOn f (fun a ha => hm a ha) (fun a ha b hb => hi a ha b hb)).trans ht

end
end ShiftedCofactor
