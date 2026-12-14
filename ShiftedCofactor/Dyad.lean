module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Coefficients

/-! # Dyadic exponential moments by prime-power removal -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

/-- Prime choices with one remnant and a fixed exponent. -/
def choicesAt (D : ℝ) (m j : ℕ) :=
  {p ∈ ⌊2*D⌋₊.primesLE | inside D (p^(j+1)*m)}

theorem inside_pos (hd : 0 < D) (h : inside D n) : 0<n :=
  Nat.cast_pos.mp (hd.trans h.1)

theorem choicesBound (hd : 0<D) (m j : ℕ) :
    ∑ p ∈ choicesAt D m j,weight p ≤ charge := by
  apply window_ratio _ (fun p h => (Nat.mem_primesLE.mp (mem_filter.mp h).1).2)
  intro p hp q hq
  have hb := (mem_filter.mp hp).2.2
  have hc := (mem_filter.mp hq).2.1
  have hm := Nat.pos_of_mul_pos_left (inside_pos hd (mem_filter.mp hp).2)
  have hu : p^(j+1)*m ≤ 4*(q^(j+1)*m) := by
    exact_mod_cast (show ((p^(j+1)*m : ℕ):ℝ) ≤ 4*↑(q^(j+1)*m : ℕ) by linarith)
  rw [← mul_assoc] at hu
  apply (Nat.pow_le_pow_iff_left (show j+1≠0 by omega)).mp
  rw [mul_pow]
  exact (Nat.le_of_mul_le_mul_right hu hm).trans
    (Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (n:=4) (by norm_num) (show 1≤j+1 by omega)))

theorem dyad_level (hd : 0<D) (ht : ∀ n ∈ F,inside D n) (hf : mild f) (j : ℕ) :
    (∑ v ∈ markedAt F j,log v.2.1*f v.1) ≤
      charge*(3/2)*((3/4)^j*(∑ m ∈ remainders F j,f m)) := by
  let g (p m : ℕ) := if inside D (p^(j+1)*m) then weight p*(3/2)*(3/4)^j*f m else 0
  have hg (p m) : 0 ≤ g p m := by
    have := weight_nonneg p
    have := hf.1 m
    unfold g
    split <;> positivity
  have h₁ (v) (h : v ∈ markedAt F j) : v.2.1 ∈ ⌊2*D⌋₊.primesLE := by
    obtain ⟨ha,hb,hc,_⟩ := erasure h
    have hw := (mem_sigma.mp (mem_sigma.mp (mem_filter.mp h).1).2).1
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hb (Nat.dvd_of_mem_primeFactors hw)).trans
      (Nat.le_floor (ht _ ha).2),hc⟩
  have h₂ (v) (h : v ∈ markedAt F j) :
      log v.2.1*f v.1 ≤ g v.2.1 (remnant v) := by
    obtain ⟨ha,_,hp,he,_⟩ := erasure h
    have ht' := ht _ ha
    have hf' := congrArg f he
    rw [map_mul,map_pow,pow_succ'] at hf'
    unfold g
    rw [he,ite_eq_left ht',← hf']
    have hu := mul_le_mul (hf.2 _ hp) (pow_le_pow_left₀ (hf.1 _) (mild_lt hf hp) j)
      (pow_nonneg (hf.1 _) _) (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (hf.1 (remnant v)))
      (log_natCast_nonneg v.2.1))
    unfold weight
    exact le_of_eq (by ring)
  apply (erase_box hg h₁ h₂).trans
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_le_sum
  intro m _
  have he : (∑ p ∈ ⌊2*D⌋₊.primesLE,g p m) =
      (∑ p ∈ choicesAt D m j,weight p)*(3/2)*(3/4)^j*f m := by
    simp_rw [sum_mul]
    rw [choicesAt,sum_filter]
  rw [he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (choicesBound hd _ _)
      (by norm_num)) (by positivity)) (hf.1 _)

/-- Any uniform bound for the residual sums after discounting by
(6/7)^j suffices. The loss is independent of the number of occurrences. -/
theorem dyad_log (hd : 0<D) (ht : ∀ n ∈ F,inside D n) (hf : mild f) (hb : 0≤B)
    (hw : ∀ j : ℕ, (6/7:ℝ)^j * (∑ m ∈ remainders F j,f m) ≤ B) :
    log D*(∑ n ∈ F,f n) ≤ 12*charge*B := by
  have hs := hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 7/8 by norm_num)
    (by norm_num)
  let T := (F.sigma labels).image (fun v => v.2.2)
  have hT := (hs.summable.sum_le_tsum T (fun _ _ => by positivity)).trans_eq hs.tsum_eq
  have hp := charge_pos
  rw [mul_sum]
  apply (sum_le_sum (s:=F) (fun n h => mul_le_mul_of_nonneg_right
    (log_le_log hd (ht n h).1.le) (hf.1 n))).trans
  rw [log_layer (fun _ h => inside_pos hd (ht _ h))]
  calc
    _ ≤ ∑ j ∈ T, charge*(3/2)*B*(7/8)^j := by
      apply sum_le_sum
      intro j _
      apply (dyad_level hd ht hf j).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hw j) (by positivity)) (by positivity))
      rw [show (3/4:ℝ) = (6/7)*(7/8) by norm_num,mul_pow]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left hT (show 0 ≤ charge*(3/2)*B by positivity)).trans_eq
      norm_num
      ring

theorem rem_bound (ht : ∀ n ∈ F,inside D n)
    (hm : m ∈ remainders F j) : m ∈ Ioc 0 ⌊2*D⌋₊ ∧ ∃ n ∈ F,m ∣ n ∧
    order n=j+1+order m := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
  obtain ⟨ha,_,_,he,hb,hc,hf⟩ := erasure hv
  exact ⟨mem_Ioc.mpr ⟨hb,hc.trans (Nat.le_floor (ht _ ha).2)⟩,
    v.1,ha,⟨_,he.symm.trans (mul_comm _ _)⟩,hf.symm⟩

end
end ShiftedCofactor
end
