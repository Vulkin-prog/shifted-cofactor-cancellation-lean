module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Collision

/-! # Explicit prime sums and arbitrary multiplicative weights -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

/-- Reciprocal weights without a prime tilt. -/
def reciprocal : ℕ →* ℝ where
  toFun n := 1/(n:ℝ)
  map_one' := by simp
  map_mul' := by intros;push_cast;ring

/-- Nonnegative completely multiplicative harmonic weights. -/
def mild (f : ℕ →* ℝ) := (∀ n, 0 ≤ f n) ∧ ∀ p : ℕ, p.Prime → f p ≤ (3/2)/p

theorem reciprocal_mild : mild reciprocal := by
  refine ⟨fun n => ?_,fun p hp => ?_⟩
  · change (0:ℝ) ≤ 1/n
    positivity
  change 1/(p:ℝ) ≤ 3/2/p
  gcongr;norm_num

theorem mild_lt (hf : mild f) (hp : p.Prime) : f p ≤ 3/4 := by
  have : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact (hf.2 p hp).trans ((div_le_div_of_nonneg_left (by norm_num)
    (show (0:ℝ)<2 by norm_num) this).trans_eq (by norm_num))

theorem telescope_sq (N : ℕ) :
    (∑ q ∈ range N, 1/(((q:ℝ)+2)*((q:ℝ)+1))) = 1-1/((N:ℝ)+1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    field_simp
    ring

/-- A square sum bound independent of the prime supply. -/
theorem prime_sq (hp : ∀ p ∈ P, Nat.Prime p) : (∑ p ∈ P, 1/(p:ℝ)^2) ≤ 1 := by
  let N := P.sup id
  have hN (p) (h : p ∈ P) : p≤N := le_sup (f:=id) h
  have ht : (∑ q ∈ range N,1/(((q:ℝ)+2)*((q:ℝ)+1))) ≤ 1 := by
    rw [telescope_sq];exact sub_le_self _ (by positivity)
  apply le_trans _ ht
  apply sum_le_sum_of_injOn (fun p => p-2)
  · intro a ha b hb he
    have := (hp a ha).two_le
    have := (hp b hb).two_le
    dsimp at he
    omega
  · intro a ha
    obtain ⟨p,hp',rfl⟩ := mem_image.mp ha
    have := hN _ hp'
    have := (hp _ hp').two_le
    exact mem_range.mpr (by omega)
  · intro p h
    have he : (p:ℝ)=↑(p-2 : ℕ)+2 := by exact_mod_cast (Nat.sub_add_cancel (hp p h).two_le).symm
    nth_rw 1 [he]
    gcongr
    nlinarith [Nat.cast_nonneg (α:=ℝ) (p-2)]
  · intros;positivity

theorem harmonic_Ioc (N : ℕ) : harmonicMass (Ioc 0 N) = harmonic N := by
  have he : Ioc 0 N=Icc 1 N := by ext; simp [Nat.succ_le_iff]
  simp [he,harmonicMass,harmonic_eq_sum_Icc]

theorem euler_sum (hf : mild f) (hp : ∀ p ∈ P, Nat.Prime p)
    (hF : ∀ n ∈ F, 0 < n ∧ n.primeFactors ⊆ P) :
    (∑ n ∈ F,f n) ≤ ∏ p ∈ P, (1-f p)⁻¹ := by
  have hl : ∀ {p : ℕ}, p.Prime → ‖f p‖<1 := by
    intro p h
    rw [norm_of_nonneg (hf.1 _)]
    linarith [mild_lt hf h]
  have he := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hl P).2
  rw [filter_true_of_mem hp] at he
  let g : {n // n ∈ F} → Nat.factoredNumbers P := fun n =>
    ⟨n, Nat.mem_factoredNumbers_of_primeFactors_subset (hF n n.2).1.ne' (hF n n.2).2⟩
  have hi : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun i : Nat.factoredNumbers P => i.val) h)
  have ht := he.summable.sum_le_tsum (F.attach.image g) (fun i _ => hf.1 i)
  rw [he.tsum_eq,sum_image hi.injOn] at ht
  rw [← sum_attach]
  exact ht

theorem euler_log (hf : mild f) (hp : ∀ p ∈ P, Nat.Prime p) :
    ∏ p ∈ P, (1-f p)⁻¹ ≤ exp ((∑ p ∈ P,f p)+9) := by
  have h (p) (h : p ∈ P) : 0 < 1-f p := by linarith [mild_lt hf (hp p h)]
  rw [← log_le_iff_le_exp (prod_pos fun p hp => inv_pos.mpr (h p hp)),
    log_prod (fun p hp => inv_ne_zero (h p hp).ne')]
  calc
    _ ≤ ∑ p ∈ P, (f p+9*(1/(p:ℝ)^2)) := by
      apply sum_le_sum
      intro p h'
      have h₁ := h p h'
      have h₂ := mild_lt hf (hp p h')
      have h₃ := hf.2 p (hp p h')
      have h₄ := hf.1 p
      apply (log_le_sub_one_of_pos (inv_pos.mpr h₁)).trans
      have h₅ : f p^2 ≤ ((3:ℝ)/2/p)^2 := by gcongr
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h₁]
      rw [div_pow,div_eq_mul_one_div] at h₅
      nlinarith [mul_le_mul_of_nonneg_right h₂ (show (0:ℝ) ≤ 1/(p:ℝ)^2 by positivity)]
    _ ≤ _ := by rw [sum_add_distrib,← mul_sum];linarith [prime_sq hp]

/-- An elementary lower Mertens bound from the geometric product. -/
theorem mertens_lower (hx : 1<X) : log (log X) ≤ primeSum X+9 := by
  have he := euler_sum (F:=Ioc 0 ⌊X⌋₊) (P:=⌊X⌋₊.primesLE)
    reciprocal_mild (fun _ h => (Nat.mem_primesLE.mp h).2) (by
      intro n h
      obtain ⟨hn,hn'⟩ := mem_Ioc.mp h
      exact ⟨hn,fun _ h => Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors h)).trans hn',
          Nat.prime_of_mem_primeFactors h⟩⟩)
  apply (log_le_iff_le_exp (log_pos hx)).mpr
  apply (log_le_harmonic_floor _ (by linarith)).trans
  rw [← harmonic_Ioc]
  exact he.trans (euler_log reciprocal_mild (fun _ h => (Nat.mem_primesLE.mp h).2))

end
end ShiftedCofactor
end
