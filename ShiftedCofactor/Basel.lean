module

public import ShiftedCofactor.Sequences
public import Mathlib.NumberTheory.ZetaValues

/-! # The explicit squarefree constant on every widening window -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

theorem basel_conditional (b : ℕ) : conditional ∅ b = 6/π^2 := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n => 1/(n:ℝ)^2
      map_zero' := by simp
      map_one' := by simp
      map_mul' := by intros;push_cast;ring }
  have hs : HasSum (fun n => f n) (π^2/6) := hasSum_zeta_two
  have he := EulerProduct.eulerProduct_completely_multiplicative (f:=f) hs.summable.norm
  rw [hs.tsum_eq] at he
  have hv := he.inv₀ (by positivity)
  rw [inv_div] at hv
  apply tendsto_nhds_unique (joint_limit ∅ b)
  apply (hv.comp (tendsto_add_atTop_nat 1)).congr
  intro z
  change (∏ p ∈ Nat.primesLE z, (1-1/(p:ℝ)^2)⁻¹)⁻¹=jointFactor ∅ b z
  simp [jointFactor,survival,prod_inv_distrib]

theorem squarefree_full {l v : ℕ → ℝ} (hb : 0<b) (hw : widening l v) :
    Tendsto (fun i => hcount (fun n => Squarefree (n+b)) ⌊l i⌋₊ ⌊v i⌋₊/
      harmonicMass (band (l i) (v i))) atTop (𝓝 (6/π^2)) := by
  have ht := window_transfer hw (natural_shift (P:=∅) (by simp) hb)
  rw [show admitted ∅ b=(fun n => Squarefree (n+b)) by funext; simp [admitted,allowed]] at ht
  simpa [sieveMass,basel_conditional] using ht

end
end ShiftedCofactor
end
