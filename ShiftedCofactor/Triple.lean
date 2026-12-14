module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Pivots

/-! # The weighted cost of three successive prime choices -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

theorem triple_nonneg (v : Triple) : 0 ≤ tripleWeight v :=
  mul_nonneg (weight_nonneg _) (mul_nonneg (weight_nonneg _) (weight_nonneg _))

theorem first_charge {A : Type} (S : Finset A) (f : A → ℕ) (g : A → ℝ)
    (hp : ∀ i ∈ S, (f i).Prime)
    (hr : ∀ i ∈ S, ∀ j ∈ S, f i ≤ 4*f j)
    (hX : 0 ≤ X)
    (hb : ∀ a, (∑ i ∈ S with f i=a, g i) ≤ X) :
    ∑ i ∈ S, weight (f i)*g i ≤ charge*X := by
  have hw : ∑ p ∈ S.image f, weight p ≤ charge := by
    apply window_ratio
    · intro p h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact hp i hi
    intro p h q e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp e
    exact hr _ hi _ hj
  apply le_trans _ (mul_le_mul_of_nonneg_right hw hX)
  rw [sum_mul,← sum_fiberwise_of_maps_to (g:=f) (t:=S.image f)
    (s:=S) (fun i hi => mem_image_of_mem _ hi)]
  apply sum_le_sum
  intro a _
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb a) (weight_nonneg _))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2]))

/-- No rectangularization of the set of allowed triples is necessary. -/
theorem triple_bound (S : Finset Triple) (h : branching S) :
    ∑ v ∈ S, tripleWeight v ≤ charge^3 := by
  have hc := charge_pos.le
  rw [show charge^3=charge*(charge*charge) by ring]
  apply first_charge S Prod.fst (fun v => weight v.2.1*weight v.2.2)
    (fun i hi => h.1 i hi 0)
    (fun i hi j hj => h.2 i hi j hj 0 (by simp)) (mul_nonneg hc hc)
  intro a
  apply first_charge _ (fun v => v.2.1) (fun v => weight v.2.2)
    (fun i hi => h.1 i (mem_filter.mp hi).1 1) _ hc
  · intro b
    let T := {v ∈ S | v.1=a}.filter (fun v => v.2.1=b)
    have ht (v : Triple) (hv : v ∈ T) : v ∈ S ∧ v.1=a ∧ v.2.1=b := by
      simpa [T,and_assoc] using hv
    have hi : Set.InjOn (fun v : Triple => v.2.2) ↑T := by
      intro u hu v hv e
      exact Prod.ext ((ht u hu).2.1.trans (ht v hv).2.1.symm)
        (Prod.ext ((ht u hu).2.2.trans (ht v hv).2.2.symm) e)
    change (∑ v ∈ T, weight v.2.2) ≤ charge
    rw [← sum_image (f:=weight) hi]
    apply window_ratio
    · intro p hp
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
      exact h.1 v (ht v hv).1 2
    intro p hp q hq
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
    apply h.2 v (ht v hv).1 w (ht w hw).1 2
    intro i h₂
    fin_cases i
    · exact (ht v hv).2.1.trans (ht w hw).2.1.symm
    · exact (ht v hv).2.2.trans (ht w hw).2.2.symm
    · exact (lt_irrefl _ h₂).elim
  intro v hv w hw
  obtain ⟨hv₁,hv₂⟩ := mem_filter.mp hv
  obtain ⟨hw₁,hw₂⟩ := mem_filter.mp hw
  apply h.2 v hv₁ w hw₁ 1
  intro i hi
  rw [show i=0 by omega]
  exact hv₂.trans hw₂.symm

end
end ShiftedCofactor
end
