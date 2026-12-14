module

public import ShiftedCofactor.Dyad

/-! # A common upper bound for large prime exponents -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

/-- Each residual class of a given order loss admits the same bound.
All divisors, including quotients by prime powers, are allowed here. -/
def envelope (F : Finset ℕ) (f : ℕ →* ℝ) (B : ℝ) :=
  ∀ G : Finset ℕ, ∀ j : ℕ, (∀ m ∈ G, 0<m ∧ ∃ n ∈ F, m ∣ n ∧
    order n=j+1+order m) → (∑ m ∈ G, f m) ≤ B

theorem rem_mass (hb : envelope F f B) (j : ℕ) :
    (∑ m ∈ remainders F j, f m) ≤ B := by
  apply hb _ j
  intro m h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  obtain ⟨ha,_,_,he,hb,_,hf⟩ := erasure hv
  exact ⟨hb,v.1,ha,⟨_,he.symm.trans (mul_comm _ _)⟩,hf.symm⟩

theorem exp_order (n p : ℕ) : n.factorization p ≤ order n := by
  rw [← labels_card,labels,card_sigma]
  simp only [card_range]
  by_cases hp : p ∈ n.primeFactors
  · exact single_le_sum (fun _ _ => Nat.zero_le _) hp
  have hz : n.factorization p=0 := Finsupp.notMem_support_iff.mp hp
  rw [hz];omega

theorem residual_power (hf : ∀ n ∈ F,¬capped n h) (hj : j<x) (hh : 2*x+2≤h)
    (hm : m ∈ remainders F j) : ∃ p, Nat.Prime p ∧ p^(x+2) ∣ m := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
  obtain ⟨ha,_,hq,he,hb,_,_⟩ := erasure hv
  have hn := hf _ ha
  unfold capped at hn
  push Not at hn
  obtain ⟨p,hp,ht⟩ := hn
  have hp' := Nat.prime_of_mem_primeFactors hp
  refine ⟨p,hp',(hp'.pow_dvd_iff_le_factorization hb.ne').mpr ?_⟩
  have hu := exp_order (v.2.1^(j+1)) p
  have ho : order (v.2.1^(j+1))=j+1 := ArithmeticFunction.cardFactors_apply_prime_pow hq
  rw [ho] at hu
  rw [← he,Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hb.ne',Finsupp.add_apply] at ht
  omega

theorem divisible_by_power (hb : envelope F f B) (hf : mild f)
    (hp : p.Prime) (hm : ∀ m ∈ G, m ∈ remainders F j ∧ p^(x+2) ∣ m) :
    (∑ m ∈ G,f m) ≤ f p^(x+2)*B := by
  let q := p^(x+2)
  let d (m : ℕ) := m/q
  have he (m) (h : m ∈ G) : q*d m=m := Nat.mul_div_cancel' (hm m h).2
  have hi : Set.InjOn d ↑G := fun a ha b hc h =>
    (he a ha).symm.trans ((congrArg (q*·) h).trans (he b hc))
  have hg : (∑ u ∈ G.image d, f u) ≤ B := by
    apply hb _ (j+(x+2))
    intro u hu
    obtain ⟨m,h,rfl⟩ := mem_image.mp hu
    obtain ⟨v,hv,hvm⟩ := mem_image.mp (hm m h).1
    obtain ⟨ha,_,_,he',hb,_,hf⟩ := erasure hv
    rw [hvm] at he' hb hf
    have hd : d m ∣ m := ⟨_,(he m h).symm.trans (mul_comm _ _)⟩
    have hd' := Nat.pos_of_dvd_of_pos hd hb
    have hq : 0<q := pow_pos hp.pos _
    have ho : order m=x+2+order (d m) := by
      have ho := congrArg order (he m h)
      rw [order_mul hq hd',show order q=x+2 from
        ArithmeticFunction.cardFactors_apply_prime_pow hp] at ho
      exact ho.symm
    exact ⟨hd',v.1,ha,hd.trans ⟨_,he'.symm.trans (mul_comm _ _)⟩,by omega⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hg (pow_nonneg (hf.1 p) (x+2)))
  rw [sum_image hi,mul_sum]
  exact le_of_eq (sum_congr rfl fun m h => (congrArg f (he m h)).symm.trans
    (by rw [map_mul];unfold q;rw [map_pow]))

theorem rare_power (hb : envelope F f B) (hf : mild f) (hB : 0≤B)
    (hm : ∀ m ∈ remainders F j,∃ p, Nat.Prime p ∧ p^(x+2) ∣ m) :
    (∑ m ∈ remainders F j,f m) ≤ 3*(6/7)^x*B := by
  choose! g hp hd using hm
  let P := (remainders F j).image g
  have hP (p) (h : p ∈ P) : Nat.Prime p := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    exact hp m hm
  have hh (p) (h : p ∈ P) :
      f p^(x+2) ≤ (1/(p:ℝ)^2)*(3*(6/7)^x) := by
    have h₁ := pow_le_pow_left₀ (hf.1 p)
      ((mild_lt hf (hP p h)).trans (by norm_num : (3:ℝ)/4 ≤ 6/7)) x
    have h₂ := pow_le_pow_left₀ (hf.1 p) (hf.2 p (hP p h)) 2
    rw [div_pow,div_eq_mul_one_div] at h₂
    rw [pow_add]
    apply (mul_le_mul h₁ h₂ (pow_nonneg (hf.1 _) 2) (by positivity)).trans
    have := mul_nonneg (show (0:ℝ) ≤ 1/(p:ℝ)^2 by positivity)
      (show (0:ℝ) ≤ (6/7)^x by positivity)
    linarith
  rw [← sum_fiberwise_of_maps_to (fun m h => mem_image_of_mem g
    (show m ∈ remainders F j from h))]
  calc
    _ ≤ ∑ p ∈ P,(1/(p:ℝ)^2)*(3*(6/7)^x)*B := by
      apply sum_le_sum
      intro p h
      refine le_trans (divisible_by_power (x:=x) (j:=j) hb hf (hP p h) ?_)
        (mul_le_mul_of_nonneg_right (hh p h) hB)
      intro m h
      obtain ⟨ha,hg⟩ := mem_filter.mp h
      exact ⟨ha,hg ▸ hd m ha⟩
    _ ≤ _ := by
      rw [← sum_mul,← sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity)
        (prime_sq hP)) hB

end
end ShiftedCofactor
end
