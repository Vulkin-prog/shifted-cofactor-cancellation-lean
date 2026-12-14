module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Volume

/-! # Extraction of the accounting scale from an actual exchange -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

variable {D A : ℝ} {q w : Quad} {o i l : Fin 4} {τ υ : Triple}

open Real
variable {η c : ℝ} {S : Finset Quad}

theorem rough_dvd (hd : n ∣ m) (hr : rough m h) : rough n h :=
  fun d hd' => hr d (hd'.trans hd)

theorem above_two (hn : 0<n) (he : 1 ≤ log n) : 2<n := by
  by_contra! h
  have ht := log_le_log (Nat.cast_pos.mpr hn) (show (n:ℝ) ≤ 2 by exact_mod_cast h)
  linarith [log_two_lt_d9]

theorem scale_large (hn : 0 < n) (he : exp (h:ℝ) ≤ log n) :
    2<n ∧ h ≤ scale n := by
  have h' := above_two hn ((one_le_exp (Nat.cast_nonneg h)).trans he)
  exact ⟨h',scale_ge (by omega) he⟩

theorem main_scale (hq : exchange D A r η h k q) :
    2 < q 1 ∧ h ≤ scale (q 1) := by
  have he := hq.2.1.1 (q 2) (Nat.dvd_mul_right _ _) hq.2.2.2.2
  have ht := log_le_log (Nat.cast_pos.mpr (hq.1.1 2))
    (show (q 2:ℝ) ≤ 2*q 1 by exact_mod_cast hq.1.2.2.2.2.le)
  rw [log_mul (by norm_num) (Nat.cast_ne_zero.mpr (hq.1.1 1).ne')] at ht
  exact scale_large (hq.1.1 _) (by linarith)

theorem residual_excess (hc : margin r η c) (hh : 4 ≤ h) (hh' : 4 ≤ η*h)
    (hd : 1<D) (ha : 1<A) (hq : exchange D A r η h k q)
    (hs : scale (residual q)<scale (q 1)) :
    order (q 0)+excess r η*scale (q 1) ≤ (order (q 3):ℝ) := by
  obtain ⟨hx,hj⟩ := main_scale hq
  obtain ⟨hx',hy'⟩ := near_dyads hq.1 hd ha hx (hh.trans hj) hs
  obtain ⟨hr,hr',he,_,hg,_⟩ := hc
  unfold excess at hg ⊢
  obtain ⟨hlegal,hreg,_,ho,_⟩ := hq
  obtain ⟨_,_,_,_,hd',ha'⟩ := hreg
  rw [leftProd,order_mul (hlegal.1 _) (hlegal.1 _),Nat.cast_add,ho] at hd'
  rw [rightProd,order_mul (hlegal.1 _) (hlegal.1 _),Nat.cast_add] at ha'
  have hu := hd'.trans (mul_le_mul_of_nonneg_left hx' (add_nonneg hr.le he.le))
  have hv := (mul_le_mul_of_nonneg_left hy' (show 0≤1-η by linarith)).trans ha'
  have hs' := hh'.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) he.le)
  linarith

/-- The unexchanged cofactor is nontrivial if both residuals are small.
Roughness then keeps the accounting scale above h. -/
theorem account_ge (hc : margin r η c) (hh : 4 ≤ h) (hh' : 4 ≤ η*h)
    (hd : 1<D) (ha : 1<A) (hq : exchange D A r η h k q) :
    h ≤ account q ∧ 2 < residual q := by
  have hj := (main_scale hq).2
  have hp : 0 < residual q := (hq.1.1 3).trans_le (le_max_right _ _)
  suffices he : h ≤ scale (residual q) by
    refine ⟨le_min hj he,?_⟩
    by_contra! hw
    have he' : scale (residual q)=0 := by
      interval_cases e : residual q <;> norm_num [scale,e,Nat.floor_eq_zero]
      exact (log_neg (log_pos (show (1:ℝ)<2 by norm_num)) (by linarith [log_two_lt_d9])).trans zero_lt_one
    omega
  by_cases hs : scale (residual q)<scale (q 1)
  · have he := residual_excess hc hh hh' hd ha hq hs
    have h₀ : 0 < excess r η * (scale (q 1):ℝ) := mul_pos hc.2.2.2.2.1 (by exact_mod_cast
      (show 0<scale (q 1) by omega))
    have h₁ : 1 < q 3 := by
      by_contra! hn
      have heq : q 3=1 := le_antisymm hn (hq.1.1 3)
      rw [heq,show order 1=0 by simp [order],Nat.cast_zero] at he
      linarith [Nat.cast_nonneg (α:=ℝ) (order (q 0))]
    have ht := hq.2.1.1 (q 3) (Nat.dvd_mul_left _ _) h₁
    have hv := log_le_log (Nat.cast_pos.mpr (hq.1.1 3))
      (Nat.cast_le.mpr (le_max_right (q 0) (q 3)))
    exact (scale_large (h:=h) hp ((le_add_of_nonneg_left (log_nonneg (by norm_num))).trans
      (ht.le.trans hv))).2
  exact hj.trans (not_lt.mp hs)

/-- The profile of all retained exchanges yields the correct side of
the generating-function bound at the scale determined by the four factors. -/
theorem scale_profile (hc : margin r η c) (hh : 4 ≤ h) (hh' : 4 ≤ η*h)
    (hd : 1<D) (ha : 1<A) (hq : exchange D A r η h k q) :
    profile r η (scale (q 1)) (account q) (ceilingAt (account q)) q := by
  obtain ⟨hs,hw⟩ := account_ge hc hh hh' hd ha hq
  obtain ⟨hu,hv⟩ := hq.2.1.2.2.2.1 _ hs
  have hx := (main_scale hq).1
  have he (hne : account q ≠ scale (q 1)) :
      scale (residual q)<scale (q 1) := lt_of_not_ge (fun h => hne (min_eq_left h))
  refine ⟨hu,hv,?_,?_,fun _ => hq.2.2.2.1,fun h => residual_excess hc hh hh' hd ha hq (he h)⟩
  · apply smooth_of_le
    rw [pickSide]
    split
    · next e => rw [e]; exact scale_upper (by omega) (by dsimp;omega)
    next e =>
      rw [account,min_eq_right (he e).le]
      exact scale_upper (by omega) ((le_max_left (q 0) (q 3)).trans (show residual q ≤ 2*residual q by omega))
  apply smooth_of_le
  rw [pickSide]
  split
  · next e => rw [e];exact scale_upper (by omega) hq.1.2.2.2.2.le
  next e =>
    rw [account,min_eq_right (he e).le]
    exact scale_upper (by omega) ((le_max_right (q 0) (q 3)).trans (show residual q ≤ 2*residual q by omega))

end
end ShiftedCofactor
end
