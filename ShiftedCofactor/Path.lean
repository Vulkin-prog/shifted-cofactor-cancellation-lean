module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Triple

/-! # Exposure along the exchange path -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

variable {D A : ℝ} {q w : Quad} {o i l : Fin 4} {τ υ : Triple}

theorem mass_nonneg (q : Quad) : 0 ≤ mass q := by unfold mass; positivity

theorem walk_injective : ∀ o : Fin 4, ∀ i j, walk o i=walk o j → i=j := by decide

theorem walk_all : ∀ o i : Fin 4, i=o ↔ ∀ j, i≠walk o j := by decide

theorem earlier : ∀ (o : Fin 4) (a : Fin 3), ∃ i : Fin 4,
    ((walk o a).val+1=i.val ∨ i.val+1=(walk o a).val) ∧ ∀ j, i=walk o j → j<a := by decide

theorem at_vertex (o : Fin 4) (τ : Triple) (j : Fin 3) :
    factor o τ (walk o j) = readPrime τ j := by
  have he (u v) : walk o u=walk o v ↔ u=v := ⟨walk_injective o _ _,congrArg (walk o)⟩
  fin_cases j <;> simp [factor,readPrime,he]

theorem at_root (o : Fin 4) (τ : Triple) : factor o τ o=1 := by
  simp [factor,(walk_all o o).mp rfl]

theorem fixed_vertex (a : Fin 3) (hi : ∀ j, i=walk o j → j<a)
    (he : ∀ j<a, readPrime τ j=readPrime υ j) : factor o τ i=factor o υ i := by
  by_cases h : i=o
  · simp [h,at_root]
  rw [walk_all] at h
  push Not at h
  obtain ⟨j,rfl⟩ := h
  rw [at_vertex,at_vertex,he j (hi j rfl)]

theorem cost_product (o : Fin 4) (q : Quad) (τ : Triple) :
    leftProd (restore o q τ)*rightProd (restore o q τ)=
      leftProd q * rightProd q * (τ.1*τ.2.1*τ.2.2) := by
  fin_cases o <;> norm_num [restore,leftProd,rightProd,walk,factor] <;> ring

theorem common_site (hq : legal D A q) (hw : legal D A w)
    (ha : i.val+1=l.val ∨ l.val+1=i.val) (he : q l=w l) : q i ≤ 4*w i := by
  obtain ⟨hp,h₀,h₃,h₁,h₂⟩ := hq
  obtain ⟨hp',h₀',h₃',h₁',h₂'⟩ := hw
  have hL : q 0*q 1 ≤ 4*(w 0*w 1) := by
    have ht : (leftProd q:ℝ) ≤ 4*(leftProd w:ℝ) := by linarith
    change leftProd q ≤ 4*leftProd w
    exact_mod_cast ht
  have hR : q 2*q 3 ≤ 4*(w 2*w 3) := by
    have ht : (rightProd q:ℝ) ≤ 4*(rightProd w:ℝ) := by linarith
    change rightProd q ≤ 4*rightProd w
    exact_mod_cast ht
  fin_cases i <;> fin_cases l <;> norm_num at ha <;> norm_num at he ⊢
  · rw [he] at hL
    exact Nat.le_of_mul_le_mul_right (by nlinarith) (hp' 1)
  · rw [he] at hL
    exact Nat.le_of_mul_le_mul_right (by nlinarith) (hp' 0)
  · omega
  · omega
  · rw [he] at hR
    exact Nat.le_of_mul_le_mul_right (by nlinarith) (hp' 3)
  · rw [he] at hR
    exact Nat.le_of_mul_le_mul_right (by nlinarith) (hp' 2)

/-- A fixed reduced quadruple can be re-expanded in many ways. Their
total logarithmic harmonic weight costs at most (4 log 4)^3. -/
theorem tree_bound (S : Finset Triple)
    (hp : ∀ τ ∈ S, ∀ j, (readPrime τ j).Prime)
    (hl : ∀ τ ∈ S, legal D A (restore o q τ)) :
    ∑ τ ∈ S, tripleWeight τ ≤ charge^3 := by
  apply triple_bound
  refine ⟨hp,?_⟩
  intro τ hτ υ hυ a ha
  obtain ⟨l,hne,hprev⟩ := earlier o a
  have he : restore o q τ l=restore o q υ l := by
    rw [restore,restore,fixed_vertex a hprev ha]
  have hh := common_site (hl _ hτ) (hl _ hυ) hne he
  simp only [restore,at_vertex] at hh
  have hpos : 0 < q (walk o a) := Nat.pos_of_mul_pos_right ((hl τ hτ).1 (walk o a))
  rw [mul_left_comm] at hh
  exact Nat.le_of_mul_le_mul_left hh hpos

end
end ShiftedCofactor
end
