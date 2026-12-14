module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.FiniteSieve
public import ShiftedCofactor.Tail

/-! # Natural density for any finite set of forbidden primes -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

theorem sieveMass_pos (hp : ∀ p ∈ P,Nat.Prime p) : 0<sieveMass P := by
  apply prod_pos
  intro p h
  rw [sub_pos,one_div]
  exact (inv_lt_one₀ (Nat.cast_pos.mpr (hp p h).pos)).mpr (Nat.one_lt_cast.mpr (hp p h).one_lt)

theorem joint_nonneg (P : Finset ℕ) (b z : ℕ) : 0≤jointFactor P b z := by
  apply prod_nonneg
  intro p h
  have ht := survival_bounds (P:=P) (b:=b) (Nat.mem_primesLE.mp h).2
  exact ht.1.trans ht.2.1

theorem joint_mono (P : Finset ℕ) (b : ℕ) : Antitone (jointFactor P b) := by
  apply antitone_nat_of_succ_le
  intro z
  unfold jointFactor
  rw [Nat.primesLE_succ]
  split
  · next hp =>
    rw [prod_insert (by simp [Nat.mem_primesLE])]
    exact mul_le_of_le_one_left (joint_nonneg _ _ _) (survival_bounds hp).2.2
  exact le_rfl

theorem joint_limit (P : Finset ℕ) (b : ℕ) :
    Tendsto (jointFactor P b) atTop (𝓝 (conditional P b)) :=
  tendsto_atTop_ciInf (joint_mono P b) ⟨0,fun _ ⟨z,hz⟩ => hz ▸ joint_nonneg _ _ z⟩

theorem conditional_lower (P : Finset ℕ) (b : ℕ) : 1/3 ≤ conditional P b :=
  ge_of_tendsto (joint_limit P b) (by
    filter_upwards [eventually_ge_atTop 8] with z hz using third P b hz)

theorem partial_limit (hs : P ⊆ z.primesLE) (b : ℕ) :
    Tendsto (frequency (pass P b z.primesLE)) atTop
      (𝓝 (sieveMass P*jointFactor P b z)) := by
  have hp (p) (h : p ∈ z.primesLE) := (Nat.mem_primesLE.mp h).2
  have he := periodic_limit (modulus_pos hp) (joint_period P z.primesLE b)
  rw [joint_count _ _ hp] at he
  simp only [prior,prod_ite_mem,inter_eq_right.mpr hs] at he
  exact he

theorem truncate_square (hb : 0<b) (hn : b≤n) (hz : 0<z) (hs : P ⊆ z.primesLE) :
    frequency (pass P b z.primesLE) n - 2/z ≤ frequency (admitted P b) n ∧
      frequency (admitted P b) n ≤ frequency (pass P b z.primesLE) n := by
  let T := {m ∈ range (n+1) | ∃ d : ℕ, z<d ∧ d^2∣m+b}
  have hT : T.card ≤ (n+b)/z := square_tail (fun m => m+b)
    (fun a b h => Nat.add_right_cancel h)
    (fun m h => by have := mem_range.mp h;omega) hz
  have h₁ : hits (n+1) (pass P b z.primesLE) ≤ hits (n+1) (admitted P b)+(n+b)/z := by
    unfold hits
    apply le_trans _ (Nat.add_le_add_left hT _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro m h
    obtain ⟨hm,he⟩ := mem_filter.mp h
    have ha : allowed P m := fun p hp => (he _ (hs hp)).1 hp
    by_cases ht : Squarefree (m+b)
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,ha,ht⟩)
    rw [Nat.squarefree_iff_prime_squarefree] at ht
    push Not at ht
    obtain ⟨p,hp,hq⟩ := ht
    rw [← sq] at hq
    have hc : z<p := lt_of_not_ge (fun h => (he p (Nat.mem_primesLE.mpr ⟨h,hp⟩)).2 hq)
    exact mem_union_right _ (mem_filter.mpr ⟨hm,p,hc,hq⟩)
  have h₂ : hits (n+1) (admitted P b) ≤ hits (n+1) (pass P b z.primesLE) := by
    unfold hits
    apply card_le_card
    intro m h
    obtain ⟨hm,ha,hb⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hm,fun p hp => ⟨ha p,by
      rw [sq];exact Nat.squarefree_iff_prime_squarefree.mp hb p (Nat.mem_primesLE.mp hp).2⟩⟩
  have hn' := hb.trans_le hn
  have ht : (n+b)/z*z ≤ 2*n := (Nat.div_mul_le_self _ _).trans (by omega)
  have ht' : (↑((n+b)/z):ℝ)/n ≤ 2/z :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast ht)
  unfold frequency
  refine ⟨?_,div_le_div_of_nonneg_right (Nat.cast_le.mpr h₂) (Nat.cast_nonneg _)⟩
  apply sub_le_iff_le_add.mpr
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr h₁) (Nat.cast_nonneg _)).trans
    (by rw [Nat.cast_add,add_div];exact add_le_add le_rfl ht')

theorem eventually_contains (hp : ∀ p ∈ P, Nat.Prime p) :
    ∀ᶠ z : ℕ in atTop,0<z ∧ P ⊆ z.primesLE := by
  filter_upwards [eventually_ge_atTop (P.sup id),eventually_gt_atTop 0] with z hz hz'
  exact ⟨hz',fun p h => Nat.mem_primesLE.mpr ⟨(le_sup (f:=id) h).trans hz,hp p h⟩⟩

/-- Natural density of the joint restriction, with no loss from
large squares. The finite discarded count is at most (N+b)/z. -/
theorem natural_shift (hp : ∀ p ∈ P,Nat.Prime p) (hb : 0<b) :
    Tendsto (frequency (admitted P b)) atTop (𝓝 (sieveMass P*conditional P b)) := by
  have ht := (joint_limit P b).const_mul (sieveMass P)
  rw [tendsto_order]
  constructor
  · intro a ha
    have he := ht.sub (tendsto_natCast_atTop_atTop.const_div_atTop (2:ℝ))
    rw [sub_zero] at he
    obtain ⟨z,⟨hz,hs⟩,hm⟩ := ((eventually_contains hp).and (he.eventually_const_lt ha)).exists
    have hv := (partial_limit hs b).sub (tendsto_const_nhds (x:=(2:ℝ)/z))
    filter_upwards [hv.eventually_const_lt hm,eventually_ge_atTop b] with n hn ht
    exact hn.trans_le (truncate_square hb ht hz hs).1
  intro a ha
  obtain ⟨z,⟨hz,hs⟩,hm⟩ := ((eventually_contains hp).and (ht.eventually_lt_const ha)).exists
  filter_upwards [(partial_limit hs b).eventually_lt_const hm,eventually_ge_atTop b]
    with n hn ht
  exact lt_of_le_of_lt (truncate_square hb ht hz hs).2 hn

end
end ShiftedCofactor
end
