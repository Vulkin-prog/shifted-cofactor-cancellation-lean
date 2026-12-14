module

public import ShiftedCofactor.Lists

/-! # A cyclic design attains certain list recovery -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

open Real Filter
open scoped ComplexConjugate Topology
variable {N E J F : Finset ℕ} {Y u : ℕ → ℕ → ℂ} {R : ℝ} {L : ℕ}

variable {p : ℕ → ℝ} {s m : ℕ} {α δ : ℝ}


theorem balanced_lists (hf : F.Nonempty) (hs : s≤F.card) :
    ∃ A : ℕ → Finset ℕ, (∀ z ∈ F,A z ⊆ F ∧ (A z).card=s) ∧
      ∀ i ∈ F, #{z ∈ F | i ∈ A z}=s := by
  have : NeZero F.card := ⟨(card_pos.mpr hf).ne'⟩
  obtain ⟨J,hj,hc⟩ := exists_subset_card_eq hs
  let e := F.equivFin
  let op (i z : ℕ) : ℕ :=
    if hi : i ∈ F then if hz : z ∈ F then
      (e.symm (e ⟨i,hi⟩+e ⟨z,hz⟩)).val else 0 else 0
  let A (z : ℕ) := {i ∈ F | op i z ∈ J}
  have hh (z : ℕ) (hz : z ∈ F) : (A z).card=s := by
    let σ := (e.trans (Equiv.addRight (e ⟨z,hz⟩))).trans e.symm
    have he := Equiv.sum_comp σ (fun i : F => if i.val ∈ J then (1:ℕ) else 0)
    have hv : (∑ i ∈ F,if op i z ∈ J then (1:ℕ) else 0) =
        ∑ i ∈ F,if i ∈ J then (1:ℕ) else 0 := by
      rw [← sum_finset_coe _ F,← sum_finset_coe _ F]
      apply Eq.trans _ he
      exact sum_congr rfl fun i _ => by simp [op,hz,σ]; rfl
    rw [sum_boole,sum_boole] at hv
    have hu : {i ∈ F | i ∈ J}=J := by
      ext i
      simp [and_iff_right_of_imp (show i ∈ J → i ∈ F from fun h => hj h)]
    rw [hu,hc] at hv
    exact hv
  refine ⟨A,fun z hz => ⟨filter_subset _ _,hh z hz⟩,?_⟩
  intro i hi
  have he : {z ∈ F | i ∈ A z}=A i := by
    ext z
    simp only [A,mem_filter]
    apply and_congr_right
    intro hz
    rw [and_iff_right hi]
    simp only [op,dite_eq_left hz,dite_eq_left hi,add_comm]
  rw [he,hh i hi]

/-- Uniform posterior on a nonempty subset. -/
def onList (J : Finset ℕ) (i : ℕ) := if i ∈ J then 1/(J.card:ℝ) else 0

theorem on_list (hj : J ⊆ F) (hp : 0<J.card) :
    posterior F (onList J) ∧ (∑ i ∈ J,onList J i)=1 ∧
    information F (onList J)=log ((F.card:ℝ)/(J.card:ℝ)) := by
  have hh : (J.card:ℝ)≠0 := (Nat.cast_pos.mpr hp).ne'
  have hs : ∑ i ∈ J, onList J i=1 := by
    rw [sum_congr (f:=onList J) rfl (g:=fun _ => 1/(J.card:ℝ)) (fun i hi => ite_eq_left hi),
      sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_self hh]
  refine ⟨⟨fun i _ => by unfold onList;split <;> positivity,?_⟩,hs,?_⟩
  · rw [← sum_sdiff hj,sum_eq_zero (f:=onList J) (fun i hi => ite_eq_right (mem_sdiff.mp hi).2),
      zero_add,hs]
  unfold information
  rw [← sum_sdiff hj,sum_eq_zero (fun i hi => by
    rw [show onList J i=0 from ite_eq_right (mem_sdiff.mp hi).2,zero_mul]),zero_add]
  have he (i) (hi : i ∈ J) : onList J i*log (onList J i*F.card)=
      onList J i*log ((F.card:ℝ)/(J.card:ℝ)) := by
    rw [show onList J i=1/(J.card:ℝ) from ite_eq_left hi,div_mul_eq_mul_div (1:ℝ) J.card F.card,one_mul]
  rw [sum_congr rfl he,← sum_mul,hs,one_mul]

/-- A channel with only M equiprobable reports on a fibre of size M
attains the exact information lower bound for certain recovery. -/
theorem optimal_lists (hf : F.Nonempty) (hs : 0<s) :
    ∃ (A : ℕ → Finset ℕ) (r : ℕ → ℕ → ℝ),
      (∀ z ∈ F,A z ⊆ F ∧ (A z).card≤s ∧ posterior F (r z) ∧
        (∑ i ∈ A z,r z i)=1 ∧
        information F (r z)=log ((F.card:ℝ)/(min s F.card:ℕ))) ∧
      ∀ i ∈ F, (∑ z ∈ F, r z i)/(F.card:ℝ)=1/F.card := by
  let k := min s F.card
  have hk : 0<k := lt_min hs (card_pos.mpr hf)
  obtain ⟨A,hA,ha⟩ := balanced_lists hf (min_le_right s F.card)
  refine ⟨A,fun z => onList (A z),?_,?_⟩
  · intro z hz
    obtain ⟨hh,he⟩ := hA z hz
    have hu := on_list hh (he.symm ▸ hk)
    rw [he] at hu
    exact ⟨hh,he.trans_le (min_le_left _ _),hu⟩
  intro i hi
  have he (z) (hz : z ∈ F) : onList (A z) i =
      if i ∈ A z then 1/(k:ℝ) else 0 := by rw [onList,(hA z hz).2]
  rw [sum_congr rfl he,← sum_filter,sum_const,nsmul_eq_mul,ha i hi]
  change ((k:ℝ)*(1/k))/F.card=_
  rw [← mul_div_assoc,mul_one,div_self (Nat.cast_pos.mpr hk).ne']

end
end ShiftedCofactor
end
