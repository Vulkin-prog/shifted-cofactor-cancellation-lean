module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.SquareDensity

/-! # Transfer of natural density to every widening harmonic window -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

variable {Q : ℕ → Prop} {δ ε C U V : ℝ}

/-- Counting error, including the contribution at zero. -/
def discrepancy (Q : ℕ → Prop) (δ : ℝ) (n : ℕ) := (hits (n+1) Q:ℝ)-δ*n

theorem discrepancy_step (Q : ℕ → Prop) (δ : ℝ) (n : ℕ) :
    discrepancy Q δ (n+1) = discrepancy Q δ n+(if Q (n+1) then 1 else 0)-δ := by
  have he : hits (n+1+1) Q=hits (n+1) Q+(if Q (n+1) then 1 else 0) := by
    simpa only [hits,sum_boole,Nat.cast_id] using
      sum_range_succ (fun i => if Q i then (1:ℕ) else 0) (n+1)
  unfold discrepancy
  rw [he]
  split <;> push_cast <;> ring

theorem discrepancy_bound (ht : Tendsto (frequency Q) atTop (𝓝 δ)) (he : 0<ε) :
    ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ,|discrepancy Q δ n| ≤ ε*n+C := by
  have hu := (tendsto_iff_norm_sub_tendsto_zero.mp ht).eventually_lt_const he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.and (eventually_gt_atTop 0))
  let C := ∑ n ∈ range N, |discrepancy Q δ n|
  have hc : 0≤C := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C,hc,fun n => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · apply le_trans _ (le_add_of_nonneg_left (by positivity : (0:ℝ)≤ε*n))
    exact single_le_sum (f:=fun n => |discrepancy Q δ n|) (fun _ _ => abs_nonneg _) (mem_range.mpr hn)
  obtain ⟨h,hp⟩ := hN n hn
  have hx : (0:ℝ)<n := by exact_mod_cast hp
  have hv : frequency Q n-δ=discrepancy Q δ n/n := by
    unfold frequency discrepancy
    field_simp
  rw [Real.norm_eq_abs,hv,abs_div,abs_of_pos hx] at h
  exact ((div_lt_iff₀ hx).mp h).le.trans (le_add_of_nonneg_right hc)

theorem hcount_step (Q : ℕ → Prop) (hn : a≤n) :
    hcount Q a (n+1)=hcount Q a n+(if Q (n+1) then 1 else 0)/((n:ℝ)+1) := by
  simp only [hcount,harmonicMass,sum_filter,sum_Ioc_succ_top hn,Nat.cast_add,Nat.cast_one]
  split <;> simp_all only [zero_div]

theorem abel_window (he : 0≤ε) (hc : 0≤C)
    (hh : ∀ n : ℕ, |discrepancy Q δ n|≤ ε*n+C) (hab : a≤b) :
    |hcount Q a b-δ*harmonicMass (Ioc a b)| ≤ ε*harmonicMass (Ioc a b)+2*(ε+C) := by
  have he₁ (n : ℕ) :
      |discrepancy Q δ n/((n:ℝ)+1)| ≤ ε+C/((n:ℝ)+1) := by
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<n+1)]
    apply (div_le_div_of_nonneg_right (hh n) (by positivity)).trans
    field_simp
    linarith
  have ht (n : ℕ) : C/((n:ℝ)+1) ≤ C :=
    div_le_self hc (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hi : |hcount Q a b-δ*harmonicMass (Ioc a b)-discrepancy Q δ b/((b:ℝ)+1)| ≤
      ε*harmonicMass (Ioc a b)+ε+2*C-C/((b:ℝ)+1) := by
    induction b, hab using Nat.le_induction with
    | base =>
      simp [hcount,harmonicMass]
      linarith [he₁ a,ht a]
    | succ n hn ih =>
      let E := hcount Q a n-δ*harmonicMass (Ioc a n)-discrepancy Q δ n/((n:ℝ)+1)
      let D := discrepancy Q δ (n+1)
      have hu : harmonicMass (Ioc a (n+1))=harmonicMass (Ioc a n)+1/((n:ℝ)+1) := by
        rw [harmonicMass,harmonicMass,sum_Ioc_succ_top hn,Nat.cast_succ]
      rw [hu,hcount_step _ hn,Nat.cast_succ]
      have hv : (hcount Q a n+(if Q (n+1) then 1 else 0)/((n:ℝ)+1)
          - δ*(harmonicMass (Ioc a n)+1/((n:ℝ)+1))-D/((n:ℝ)+1+1)) =
          E + D/((n:ℝ)+1+1)/((n:ℝ)+1) := by
        unfold E D
        rw [discrepancy_step]
        field_simp
        ring
      rw [hv]
      apply (abs_add_le _ _).trans
      have hw := he₁ (n+1)
      rw [Nat.cast_succ] at hw
      rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<n+1)]
      apply le_trans (add_le_add ih (div_le_div_of_nonneg_right hw (by positivity)))
      apply le_of_eq
      field_simp
      ring
  have hw := he₁ b
  rw [abs_le] at hi hw ⊢
  constructor <;> linarith

end
end ShiftedCofactor
end
