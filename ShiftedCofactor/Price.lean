module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Splits

/-! # Summing multiplicities against the two harmonic marginals -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

variable {D A : ℝ} {q w : Quad} {o i l : Fin 4} {τ υ : Triple}

open Real
variable {η c : ℝ} {S : Finset Quad} {F G : Finset ℕ}

/-- The two products of a reduced quadruple. -/
def projects (q : Quad) := (leftProd q,rightProd q)

theorem harmonic_nonneg (F : Finset ℕ) : 0 ≤ harmonicMass F :=
  sum_nonneg fun _ _ => by positivity

/-- Uniform count on each fibre of the two reduced products, with the
extra exponential saving for separated scales. -/
theorem same_products (hc : margin r η c) (hs : s ≤ j)
    (hp : ∀ q ∈ S, reducedProfile r η j s z q)
    (h : ∀ q ∈ S, projects q=(d,m)) :
    (S.card:ℝ) ≤ exp (log r⁻¹+s-c*j) := by
  rcases S.eq_empty_or_nonempty with hS|⟨q,hq⟩
  · simp [hS,(exp_pos _).le]
  obtain ⟨hd,hm⟩ := Prod.mk.inj (h q hq)
  have hq' := hp q hq
  have hd₀ : 0<d := hd ▸ mul_pos (hq'.1 0) (hq'.1 1)
  have hm₀ : 0<m := hm ▸ mul_pos (hq'.1 2) (hq'.1 3)
  have h₁ := hq'.2.1
  have h₂ := hq'.2.2.1
  rw [hd] at h₁
  rw [hm] at h₂
  have hi : Set.InjOn (pickSide j s) ↑S := by
    intro u hu v hv he
    have hu' := (h u hu).trans (h v hv).symm
    exact recover_split (hp _ hu).1 (congrArg Prod.fst hu') (congrArg Prod.snd hu') he
  let T := S.image (pickSide j s)
  have hx : ∀ v ∈ T, v.1 ∣ d ∧ smooth v.1 z := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    rw [← (Prod.mk.inj (h w hw)).1]
    exact ⟨(pick_divides w j s).1,(hp w hw).2.2.2.1⟩
  have hy : ∀ v ∈ T, v.2 ∣ m ∧ smooth v.2 z := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    rw [← (Prod.mk.inj (h w hw)).2]
    exact ⟨(pick_divides w j s).2,(hp w hw).2.2.2.2.1⟩
  rw [← card_image_of_injOn hi]
  by_cases e : s=j
  · subst s
    apply direct_count T hd₀ hm₀ hx hy hc h₁ h₂
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact (hp w hw).2.2.2.2.2.1 rfl
  apply reverse_count T hd₀ hm₀ hx hy hc hs h₁ h₂
  intro v hv
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  exact (hp w hw).2.2.2.2.2.2 e

theorem reduced_harmonic (hc : margin r η c) (hs : s ≤ j)
    (hp : ∀ q ∈ S, reducedProfile r η j s z q)
    (h : ∀ q ∈ S, leftProd q ∈ F ∧ rightProd q ∈ G) :
    (∑ q ∈ S, mass q) ≤ exp (log r⁻¹+s-c*j) * (harmonicMass F * harmonicMass G) := by
  have ht (q) (hq : q ∈ S) : projects q ∈ F ×ˢ G := mem_product.mpr (h _ hq)
  have he : harmonicMass F * harmonicMass G =
      ∑ z ∈ F ×ˢ G, 1/((z.1:ℝ)*z.2) := by
    rw [harmonicMass,harmonicMass,sum_product,sum_mul]
    simp_rw [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he,← sum_fiberwise_of_maps_to ht,mul_sum]
  apply sum_le_sum
  rintro ⟨d,m⟩ _
  let T := {q ∈ S | projects q=(d,m)}
  have hb := same_products (S:=T) hc hs (fun q hq => hp q (mem_filter.mp hq).1)
    (fun q hq => (mem_filter.mp hq).2)
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (by dsimp;positivity))
  rw [← nsmul_eq_mul,← sum_const]
  apply le_of_eq
  apply sum_congr rfl
  intro q hq
  obtain ⟨hu,hv⟩ := Prod.mk.inj (mem_filter.mp hq).2
  rw [mass,hu,hv]

/-- The upper bound per root and pair of shells. The factor exp(s)
in the count disappears completely. -/
theorem fixed_root (hc : margin r η c) (hs : s ≤ j)
    (hl : ∀ q ∈ S, legal D A q) (hb : ∀ q ∈ S, ∀ i, capped (q i) h)
    (hp : ∀ q ∈ S, profile r η j s z q) (hx : 0 < X)
    (hw : ∀ q ∈ S, X*exp s ≤ logSizes o q)
    (hf : ∀ w ∈ reduced o S, leftProd w ∈ F ∧ rightProd w ∈ G) :
    (∑ q ∈ S, mass q) ≤
      (h:ℝ)^3*charge^3*r⁻¹*exp (-c*j)*(harmonicMass F*harmonicMass G)/X := by
  have h₁ := peel_bound hl hb hw
  have hp' (w) (hw : w ∈ reduced o S) : reducedProfile r η j s z w := by
    obtain ⟨⟨q,τ⟩,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨hq,hτ⟩ := mem_sigma.mp hz
    exact retained_profile hτ (hl _ hq).1 (hp q hq)
  have h₂ := reduced_harmonic hc hs hp' hf
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₂ (pow_nonneg charge_pos.le _)) (by positivity))
  rw [sub_eq_add_neg,exp_add,exp_add,exp_log (inv_pos.mpr hc.1)] at h₃
  rw [le_div_iff₀ hx]
  apply le_of_mul_le_mul_left _ (exp_pos (s:ℝ))
  rw [neg_mul]
  linarith

end
end ShiftedCofactor
end
