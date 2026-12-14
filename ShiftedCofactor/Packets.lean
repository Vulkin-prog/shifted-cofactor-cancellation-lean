module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Mertens

/-! # Reassembling one marked prime, with multiplicity -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

theorem coefficient_zero (L : ℝ) : coefficient L 0=1 := by simp [coefficient]

theorem coefficient_pos (hL : 0<L) (k : ℕ) : 0<coefficient L k := by
  unfold coefficient
  positivity

theorem coefficient_step (L : ℝ) (k : ℕ) :
    ((k:ℝ)+1)*coefficient L (k+1)=L*coefficient L k := by
  rw [coefficient,coefficient,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one]
  field_simp

theorem coefficient_mono (hk : k ≤ L) (ha : a≤k) :
    coefficient L a ≤ coefficient L k := by
  induction k, ha using Nat.le_induction with
  | base => exact le_rfl
  | succ k ha ih =>
    rw [Nat.cast_succ] at hk
    apply (ih (by linarith)).trans
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<k+1 by positivity)
    rw [coefficient_step]
    exact mul_le_mul_of_nonneg_right hk (coefficient_pos (by linarith [Nat.cast_nonneg (α:=ℝ) k]) _).le

theorem factorial_ratio (hl : 0<L) (hk : k ≤ t*L)
    (hy : 0 ≤ Y) (hx : 0 ≤ X) (hb : Y≤L+X) :
    coefficient Y k ≤ exp (t*X)*coefficient L k := by
  rw [coefficient,coefficient,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : Y ≤ exp (X/L)*L := by
    have hn := mul_le_mul_of_nonneg_right (add_one_le_exp (X/L)) hl.le
    rw [add_mul,div_mul_cancel₀ _ hl.ne',one_mul] at hn
    linarith
  apply (pow_le_pow_left₀ hy he k).trans
  rw [mul_pow,← exp_natCast_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply exp_le_exp.mpr
  rw [← mul_div_assoc,div_le_iff₀ hl]
  linarith [mul_le_mul_of_nonneg_right hk hx]

theorem marked (T : Finset (ℕ × ℕ)) {g : ℕ → ℝ}
    (hg : ∀ n, 0 ≤ g n)
    (hf : ∀ n ∈ F, 0<n ∧ order n=k)
    (ht : ∀ t ∈ T, t.1.Prime ∧ t.1*t.2 ∈ F) :
    (∑ t ∈ T, g (t.1*t.2)) ≤ (k:ℝ)*(∑ n ∈ F, g n) := by
  let enc (t : ℕ × ℕ) : Σ _ : ℕ, Occurrence := ⟨t.1*t.2,⟨t.1,0⟩⟩
  have hi : Set.InjOn enc ↑T := by
    rintro ⟨p,n⟩ ht₁ ⟨q,m⟩ ht₂ h
    have h₁ : p=q := congrArg (fun z : Σ _ : ℕ, Occurrence => z.2.1) h
    have h₂ : p*n=q*m := congrArg Sigma.fst h
    subst q
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (ht _ ht₁).1.pos h₂)
  have hs : T.image enc ⊆ F.sigma labels := by
    intro t h
    obtain ⟨⟨p,n⟩,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hp,hn⟩ : p.Prime ∧ p*n ∈ F := ht _ hz
    have hn' := (hf _ hn).1
    have hq : p ∈ (p*n).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_mul_right _ _,hn'.ne'⟩
    exact mem_sigma.mpr ⟨hn,mem_sigma.mpr ⟨hq,mem_range.mpr
      ((hp.pow_dvd_iff_le_factorization hn'.ne').mp (by rw [pow_one];exact Nat.dvd_mul_right _ _))⟩⟩
  have he : (∑ z ∈ F.sigma labels, g z.1) = (k:ℝ)*(∑ n ∈ F,g n) := by
    rw [sum_sigma,mul_sum]
    exact sum_congr rfl fun n h => by simp [labels_card,(hf _ h).2]
  rw [← he]
  exact sum_le_sum_of_injOn enc hi hs (fun _ _ => le_rfl) (fun z _ _ => hg z.1)

/-- A linear cutoff on the logarithm of a number. -/
def wedge (B : ℝ) (n : ℕ) := (max 0 (B-log n))/(n:ℝ)

theorem wedge_nn (B : ℝ) (n : ℕ) : 0 ≤ wedge B n :=
  div_nonneg (le_max_left _ _) (Nat.cast_nonneg _)

theorem wedge_mul (hp : 0<p) (hn : 0<n) :
    wedge B (p*n) = 1/(p:ℝ)*wedge (B-log p) n := by
  rw [wedge,wedge,Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr hp.ne')
    (Nat.cast_ne_zero.mpr hn.ne'),← sub_sub]
  ring

theorem wedge_step (hp : ∀ p ∈ P, Nat.Prime p) (hn : 0<n) (hb : B ≤ log n) :
    (∑ p ∈ P, 1/(p:ℝ)*(∑ m ∈ packet n k, wedge (B-log p) m)) ≤
    ((k:ℝ)+1)*(∑ m ∈ packet n (k+1), wedge B m) := by
  let T := P ×ˢ packet n k
  have ht (t) (h : t ∈ T) : t.1.Prime ∧ t.2 ∈ packet n k := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    exact ⟨hp _ h₁,h₂⟩
  simp_rw [mul_sum]
  rw [← sum_product']
  have he : (∑ t ∈ T, 1/(t.1:ℝ)*wedge (B-log t.1) t.2) =
      ∑ t ∈ T with t.1*t.2 ≤ n, wedge B (t.1*t.2) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro t h
    rw [← wedge_mul (ht _ h).1.pos (mem_Ioc.mp (mem_filter.mp (ht _ h).2).1).1]
    split
    · rfl
    next h' =>
      have ha := hb.trans (log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr (Nat.le_of_not_ge h')))
      rw [wedge,max_eq_left (sub_nonpos.mpr ha),zero_div]
  rw [he,← Nat.cast_succ,← mul_sum]
  apply marked _ (wedge_nn _)
  · exact fun n h => ⟨(mem_Ioc.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  intro t h
  obtain ⟨hh,hh'⟩ := mem_filter.mp h
  obtain ⟨hp',ht'⟩ := ht _ hh
  obtain ⟨hm,ho⟩ := mem_filter.mp ht'
  have hm' := (mem_Ioc.mp hm).1
  exact ⟨hp',mem_filter.mpr ⟨mem_Ioc.mpr ⟨mul_pos hp'.pos hm',hh'⟩,
    by rw [order_mul hp'.pos hm',order_prime hp',ho,add_comm]⟩⟩

end
end ShiftedCofactor
end
