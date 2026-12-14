module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.LocalSquare

/-! # A finite product for the two simultaneous tests -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

/-- Finite approximation to the joint restriction. -/
def pass (P : Finset ℕ) (b : ℕ) (F : Finset ℕ) (n : ℕ) :=
  ∀ p ∈ F,localPass P b p n

/-- Product modulus for the finite sieve. -/
def modulus (F : Finset ℕ) := ∏ p ∈ F,p^2

theorem local_period (P : Finset ℕ) (p b : ℕ) :
    periodic (p^2) (localPass P b p) := by
  intro u v he
  have h₁ : p ∣ u ↔ p ∣ v := he.dvd_iff (by rw [sq];exact Nat.dvd_mul_right _ _)
  have h₂ : p^2 ∣ u+b ↔ p^2 ∣ v+b := (he.add_right b).dvd_iff (dvd_refl _)
  simp only [localPass,h₁,h₂]

theorem joint_period (P F : Finset ℕ) (b : ℕ) :
    periodic (modulus F) (pass P b F) := by
  intro u v he
  exact forall_congr' fun p => forall_congr' fun hp =>
    local_period P p b u v (he.of_dvd (dvd_prod_of_mem (fun q : ℕ => q^2) hp))

theorem modulus_pos (hf : ∀ p ∈ F,Nat.Prime p) : 0<modulus F :=
  prod_pos fun p hp => pow_pos (hf p hp).pos _

theorem joint_count (P : Finset ℕ) (b : ℕ) (hf : ∀ p ∈ F,Nat.Prime p) :
    (hits (modulus F) (pass P b F):ℝ)/modulus F =
    (∏ p ∈ F,prior P p)*(∏ p ∈ F,survival P b p) := by
  induction F using Finset.induction_on with
  | empty => simp [modulus,pass,hits]
  | @insert p F h ih =>
    have hp := hf _ (mem_insert_self p F)
    have ht (q) (hq : q ∈ F) := hf q (mem_insert_of_mem hq)
    have hm : modulus (insert p F)=p^2*modulus F := prod_insert h
    have he (n) : pass P b (insert p F) n ↔ localPass P b p n ∧ pass P b F n := by
      simp [pass]
    have hc : (p^2).Coprime (modulus F) :=
      (Nat.coprime_prod_right_iff.mpr (fun q hq =>
        ((Nat.coprime_primes hp (ht q hq)).mpr (fun e => h (e ▸ hq))).pow_right 2)).pow_left 2
    rw [hm,hits_iff he,hits_crt (pow_pos hp.pos _) (modulus_pos ht) hc
      (local_period P p b) (joint_period P F b),Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
      mul_div_mul_comm,local_fraction hp,ih ht,prod_insert h,prod_insert h]
    ring

theorem restricted_fraction (hs : barred h ⊆ z.primesLE) :
    (hits (modulus z.primesLE) (pass (barred h) b z.primesLE):ℝ)/modulus z.primesLE =
    rho h * jointFactor (barred h) b z := by
  rw [joint_count _ _ (fun _ h => (Nat.mem_primesLE.mp h).2),jointFactor]
  simp only [prior,prod_ite_mem,inter_eq_right.mpr hs,rho]

theorem survival_bounds (hp : p.Prime) :
    0 ≤ artin p ∧ artin p ≤ survival P b p ∧ survival P b p ≤ 1 := by
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ha : 0<(p:ℝ)*(p-1:ℝ) := by nlinarith
  have hb : (p:ℝ)*(p-1:ℝ) ≤ (p:ℝ)^2 := by linarith
  have he : 1/((p:ℝ)^2) ≤ 1/((p:ℝ)*(p-1:ℝ)) :=
    div_le_div_of_nonneg_left zero_le_one ha hb
  have ht : 1/((p:ℝ)*(p-1:ℝ)) ≤ 1 := by rw [div_le_iff₀ ha];nlinarith
  have hu : 0 ≤ 1/(p:ℝ)^2 := by positivity
  unfold artin survival
  split_ifs <;> exact ⟨by linarith,by linarith,by linarith⟩

theorem joint_lower (hf : ∀ p ∈ F,Nat.Prime p) :
    (∏ p ∈ F,artin p) ≤ ∏ p ∈ F,survival P b p := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert p F h ih =>
    have hp := hf _ (mem_insert_self p F)
    have ht (q) (hq : q ∈ F) := hf q (mem_insert_of_mem hq)
    rw [prod_insert h,prod_insert h]
    have ha := survival_bounds (P:=P) (b:=b) hp
    exact mul_le_mul ha.2.1 (ih ht)
      (prod_nonneg fun q hq => (survival_bounds (P:=P) (b:=b) (ht q hq)).1) (ha.1.trans ha.2.1)

theorem artin_lower (hz : 8≤z) :
    (z:ℝ)/(3*(z-1:ℝ)) ≤ ∏ p ∈ z.primesLE,artin p := by
  induction z, hz using Nat.le_induction with
  | base =>
    have he : Nat.primesLE 8 = {2,3,5,7} := by decide
    rw [he]
    norm_num [artin]
  | succ z hz ih =>
    have ha : (8:ℝ) ≤ z := by exact_mod_cast hz
    have hb : (0:ℝ)<z-1 := by linarith
    have hc : (0:ℝ)<z := by linarith
    rw [Nat.primesLE_succ,Nat.cast_succ,add_sub_cancel_right]
    split
    · next hp =>
      have hq : z+1 ∉ z.primesLE := by simp [Nat.mem_primesLE]
      rw [prod_insert hq]
      have ht := (survival_bounds (P:=∅) (b:=1) hp).1
      apply le_trans _ (mul_le_mul_of_nonneg_left ih ht)
      rw [artin,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp
      nlinarith
    apply le_trans _ ih
    field_simp
    nlinarith

/-- The absolute lower bound one third is independent of both the
finite sieve and the shift. -/
theorem third (P : Finset ℕ) (b : ℕ) (hz : 8≤z) : 1/3 ≤ jointFactor P b z := by
  have ha : (8:ℝ) ≤ z := by exact_mod_cast hz
  apply le_trans _ ((artin_lower hz).trans (joint_lower (fun _ h => (Nat.mem_primesLE.mp h).2)))
  rw [le_div_iff₀ (by linarith : (0:ℝ) < 3*(z-1:ℝ))]
  linarith

end
end ShiftedCofactor
end
