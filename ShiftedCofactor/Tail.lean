module

/- Adapted from small-roots-fundamental-units-lean, SmallRoots/Tail.lean, by Brice Pouly.
   Apache-2.0, commit 90e1295fb8a3c30fe48192298347568c6b44dc41. See docs/reuse.json. -/

public import ShiftedCofactor.GcdTail

/-! # The discarded denominators with no square-root error -/
open Finset
open scoped Classical
namespace ShiftedCofactor
public section
variable {X z H : ℕ} {S : Finset ℕ}

theorem count_multiples (f : ℕ → ℕ) (hi : Function.Injective f)
    (h : ∀ n ∈ S, 1 ≤ f n ∧ f n ≤ H) (d : ℕ) (hd : 0<d) :
    #{n ∈ S | d∣f n} ≤ H/d := by
  refine count_image (T:=Icc 1 (H/d)) (fun n => f n/d) ?_ ?_ (by simp)
  · intro n hn
    obtain ⟨hn',he⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr
      (by rw [one_mul];exact Nat.le_of_dvd (h n hn').1 he),
      Nat.div_le_div_right (h n hn').2⟩
  intro a ha b hb he
  apply hi
  simpa only [Nat.div_mul_cancel (mem_filter.mp ha).2,
    Nat.div_mul_cancel (mem_filter.mp hb).2] using congrArg (fun x => x*d) he

theorem square_tail (f : ℕ → ℕ) (hi : Function.Injective f)
    (h : ∀ n ∈ S, 1 ≤ f n ∧ f n ≤ H) (hz : 0<z) :
    #{n ∈ S | ∃ d : ℕ, z<d ∧ d^2∣f n} ≤ H/z := by
  apply (Nat.le_div_iff_mul_le hz).mpr
  refine cover_square H hz (le_max_left z H) (fun d => S.filter fun n => d^2∣f n) ?_ ?_
  · intro n hn
    obtain ⟨hn',d,hd,he⟩ := mem_filter.mp hn
    have hh := Nat.le_of_dvd (h n hn').1 he
    exact ⟨d,hd,le_max_of_le_right ((by nlinarith : d≤d^2).trans
      (hh.trans (h n hn').2)),mem_filter.mpr ⟨hn',he⟩⟩
  intro d hd _
  have := hz.trans hd
  exact (Nat.le_div_iff_mul_le (by positivity : 0<d^2)).mp (count_multiples f hi h _ (by positivity))

end
end ShiftedCofactor
