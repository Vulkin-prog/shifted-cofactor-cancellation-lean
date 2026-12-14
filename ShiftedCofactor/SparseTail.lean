module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.OneSided

/-! # Summing the one-sided estimate over every admissible divisor -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

variable {U V : ℝ}

theorem residual_vanishes : Tendsto residualLoss atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-(1:ℝ)/20)).le
    (exp_lt_one_iff.mpr (by norm_num))
  have he := (ht.const_mul (6*front)).mul_const (1-exp (-(1:ℝ)/20))⁻¹
  rw [mul_zero,zero_mul] at he
  apply he.congr
  intro n
  rw [residualLoss,← exp_natCast_mul]
  ring_nf

theorem conditioned_sparse (hc : margin (1/16) η c)
    (hd : 1<D) (hy : d ∈ layer D k) (hr : rough d h) (he : usual (1/16) η h d)
    (hu : 1≤U) (hv : U≤V) (hw : 1≤harmonicMass (band U V))
    (ht : ∀ m ∈ F, m ∈ band U V ∧ rival D k d m) :
    harmonicMass F ≤ residualLoss h*harmonicMass (band U V) := by
  have hp : 0<d := Nat.cast_pos.mp ((zero_lt_one.trans hd).trans ((in_layer hd).mp hy).1)
  have hx (m) (hm : m ∈ F) : ∃ i x, (2<x ∧ x∣d ∧ scale x=h+i) ∧
      ∃ y, y∣m ∧ x<2*y ∧ y<2*x ∧ order y=order x := by
    obtain ⟨hb,hb'⟩ := ht m hm
    have hm' := Nat.zero_lt_of_lt (mem_Ioc.mp hb).1
    obtain ⟨u,x,y,v,_,hx,_,_,ha,hb,hc,hd,ho,_⟩ := exchange_factors hd hy hm' hb'
    have hd' : x∣d := ⟨u,ha.symm.trans (mul_comm _ _)⟩
    have hn := hr x hd' hx
    obtain ⟨ht',hv'⟩ := scale_large (h:=h) (Nat.zero_lt_of_lt hx)
      (by linarith [log_nonneg (show (1:ℝ)≤2 by norm_num)])
    exact ⟨scale x-h,x,⟨ht',hd',(Nat.add_sub_of_le hv').symm⟩,y,⟨v,hb.symm⟩,hc,hd,ho.symm⟩
  choose! g hg using hx
  have hu' (i) (_ : i ∈ F.image g) :
      harmonicMass {m ∈ F | g m=i} ≤ 6*front*exp (-(h:ℝ)/20)*
        exp (-(1:ℝ)/20)^i*harmonicMass (band U V) := by
    have hl : (level d (ceilingAt (h+i)):ℝ) ≤ 3/8*(h+i:ℕ) := by
      have hm := hc.2.2.2.2.1
      unfold excess at hm
      exact (he.2 _ (by omega)).trans (mul_le_mul_of_nonneg_right
        (by linarith) (Nat.cast_nonneg _))
    apply le_trans (sparse_shell hp hl hu hv hw ?_)
    · rw [Nat.cast_add,← exp_natCast_mul,mul_assoc (6*front) (exp (-(h:ℝ)/20)),← exp_add]
      exact le_of_eq (by ring_nf)
    intro m hm
    obtain ⟨hm',hg'⟩ := mem_filter.mp hm
    exact ⟨(ht _ hm').1,hg' ▸ hg m hm'⟩
  have hv := sum_le_sum hu'
  rw [← sum_mul,← mul_sum] at hv
  have hs := hasSum_geometric_of_lt_one (exp_pos (-(1:ℝ)/20)).le
    (exp_lt_one_iff.mpr (by norm_num))
  have hh := (hs.summable.sum_le_tsum (F.image g) (fun _ _ => by positivity)).trans_eq hs.tsum_eq
  have hf := front_pos
  unfold harmonicMass
  rw [← sum_fiberwise_of_maps_to (fun n hn => mem_image_of_mem g (show n ∈ F from hn))]
  exact hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
    (harmonic_nonneg _))

theorem small_margin : ∃ η c, margin (1/16) η c := by
  apply choose_margin (by norm_num) (by norm_num)
  unfold J
  have h₀ := log_le_sub_one_of_pos (show (0:ℝ)<1+1/16 by norm_num)
  rw [one_div,log_inv,show (16:ℝ)=2^4 by norm_num,log_pow]
  norm_num
  norm_num at h₀
  linarith [log_two_lt_d9]

end
end ShiftedCofactor
end
