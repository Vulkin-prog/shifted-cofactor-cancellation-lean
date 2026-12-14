module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Cofactor

/-! # Summing the discarded profile and power classes -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

theorem hm_subset (ht : F ⊆ G) : harmonicMass F ≤ harmonicMass G :=
  sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity)

theorem hm_union (hu : P ⊆ F ∪ G) :
    harmonicMass P ≤ harmonicMass F+harmonicMass G := by
  apply (hm_subset hu).trans
  unfold harmonicMass
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

theorem profile_all (ht : 0<η) (hb : 0≤B)
    (hu : ∀ j : ℕ, ∀ G ⊆ F, (∀ n ∈ G,(r+η)*j ≤ level n (ceilingAt j)) →
      harmonicMass G ≤ front*exp (-(perturb η)^2*j)*B)
    (he : ∀ n ∈ F, ∃ j ≥ h,(r+η)*j ≤ level n (ceilingAt j)) :
    harmonicMass F ≤ front*exp (-(perturb η)^2*h)*(1-exp (-(perturb η)^2))⁻¹*B := by
  have hy (n) (hn : n ∈ F) : ∃ i : ℕ,
      (r+η)*(h+i : ℕ) ≤ level n (ceilingAt (h+i)) := by
    obtain ⟨j,hj,he⟩ := he n hn
    exact ⟨j-h,by rwa [Nat.add_sub_of_le hj]⟩
  choose! g hg using hy
  have ha : 0<perturb η := by unfold perturb;positivity
  let c := -(perturb η)^2
  have hs := hasSum_geometric_of_lt_one (exp_pos c).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos (sq_pos_of_pos ha)))
  have hw := (hs.summable.sum_le_tsum (F.image g) (fun _ _ => by positivity)).trans_eq hs.tsum_eq
  have hp := front_pos
  have hv (i) (_ : i ∈ F.image g) :
      harmonicMass {n ∈ F | g n=i} ≤ front*exp (c*h)*exp c^i*B := by
    have hi : ∀ n ∈ {n ∈ F | g n=i}, (r+η)*(h+i : ℕ) ≤ level n (ceilingAt (h+i)) := by
      intro n hn
      obtain ⟨hm,hr⟩ := mem_filter.mp hn
      exact hr ▸ hg n hm
    apply (hu (h+i) _ (filter_subset _ _) hi).trans_eq
    rw [Nat.cast_add,mul_add,exp_add,← exp_natCast_mul,mul_comm (i:ℝ)]
    unfold c
    ring
  have hh := sum_le_sum hv
  rw [← sum_mul,← mul_sum] at hh
  unfold harmonicMass
  rw [← sum_fiberwise_of_maps_to (fun n hn => mem_image_of_mem g (show n ∈ F from hn))]
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) hb)

theorem exceptional (ht : 0<η) (hb : 0≤B)
    (hu : ∀ j : ℕ, ∀ G ⊆ F, (∀ n ∈ G,(r+η)*j ≤ level n (ceilingAt j)) →
      harmonicMass G ≤ front*exp (-(perturb η)^2*j)*B)
    (hp : ∀ G ⊆ F,(∀ n ∈ G,¬capped n h) → harmonicMass G ≤ front*(3*(6/7)^x)*B)
    (he : ∀ n ∈ F, ¬usual r η h n) :
    harmonicMass F ≤ discarded η h x*B := by
  let G := {n ∈ F | capped n h}
  let H := {n ∈ F | ¬capped n h}
  have hi : F ⊆ G ∪ H := fun n hn => by
    by_cases hc : capped n h
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,hc⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hn,hc⟩)
  have hw (n) (hn : n ∈ G) : ∃ j ≥ h,(r+η)*j ≤ level n (ceilingAt j) := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hn
    have hh : ¬∀ j ≥ h,level n (ceilingAt j) ≤ (r+η)*j := fun h => he n ha ⟨hb,h⟩
    push Not at hh
    obtain ⟨j,hj,hk⟩ := hh
    exact ⟨j,hj,hk.le⟩
  have hv := profile_all ht hb (fun j S hs => hu j S
    (hs.trans (filter_subset _ _))) hw
  have ha := hp H (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  apply ((hm_union hi).trans (add_le_add hv ha)).trans_eq
  unfold discarded;ring

end
end ShiftedCofactor
end
