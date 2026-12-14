module

public import ShiftedCofactor.Packets

/-! # Removing prime powers at a prescribed occurrence -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

/-- One input integer and one labelled occurrence in it. -/
abbrev Mark := Σ _ : ℕ, Occurrence

/-- The part left after removing all copies up to a given occurrence. -/
def remnant (v : Mark) := v.1 / v.2.1^(v.2.2+1)

/-- The j-th occurrence of each possible prime in the input population. -/
def markedAt (F : Finset ℕ) (j : ℕ) :=
  {v ∈ F.sigma labels | v.2.2=j}

/-- The remaining integers, with repetitions removed. -/
def remainders (F : Finset ℕ) (j : ℕ) := (markedAt F j).image remnant

variable {v : Mark}

theorem erasure (h : v ∈ markedAt F j) :
    v.1 ∈ F ∧ 0<v.1 ∧ v.2.1.Prime ∧ v.2.1^(j+1)*remnant v=v.1 ∧
    0<remnant v ∧ remnant v ≤ v.1 ∧ j+1+order (remnant v)=order v.1 := by
  obtain ⟨ha,he⟩ := mem_filter.mp h
  obtain ⟨hb,hc⟩ := mem_sigma.mp ha
  obtain ⟨hp,hi⟩ := mem_sigma.mp hc
  obtain ⟨hq,_,hn⟩ := Nat.mem_primeFactors.mp hp
  have hd : v.2.1^(j+1) ∣ v.1 := (hq.pow_dvd_iff_le_factorization hn).mpr
    (he ▸ mem_range.mp hi)
  have hr : v.2.1^(j+1)*remnant v=v.1 := by
    rw [remnant,he];exact Nat.mul_div_cancel' hd
  have hd' : remnant v ∣ v.1 := ⟨_,hr.symm.trans (mul_comm _ _)⟩
  have hu := Nat.pos_of_dvd_of_pos hd' (Nat.pos_of_ne_zero hn)
  refine ⟨hb,Nat.pos_of_ne_zero hn,hq,hr,hu,Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd',?_⟩
  have ht := congrArg order hr
  rw [order_mul (pow_pos hq.pos _) hu,show order (v.2.1^(j+1))=j+1 from
    ArithmeticFunction.cardFactors_apply_prime_pow hq] at ht
  exact ht

theorem remnant_layer (h : m ∈ remainders (packet n k) j) :
    m ∈ packet n (k-(j+1)) := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  obtain ⟨ht,_,_,_,hu,ha,hb⟩ := erasure hv
  obtain ⟨hq,hr⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hu,ha.trans (mem_Ioc.mp hq).2⟩,by omega⟩

theorem encode_erasure :
    Set.InjOn (fun v : Mark => (v.2.1,remnant v)) ↑(markedAt F j) := by
  intro u hu v hv h
  obtain ⟨hp,hm⟩ := Prod.mk.inj h
  have hn : u.1=v.1 := by
    rw [← (erasure hu).2.2.2.1,← (erasure hv).2.2.2.1,hp,hm]
  exact Sigma.ext hn (heq_of_eq (Sigma.ext hp (heq_of_eq
    ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm))))

theorem erase_box {g : ℕ → ℕ → ℝ} {w : Mark → ℝ}
    (hg : ∀ p m,0 ≤ g p m)
    (hp : ∀ v ∈ markedAt F j, v.2.1 ∈ P)
    (hw : ∀ v ∈ markedAt F j, w v ≤ g v.2.1 (remnant v)) :
    (∑ v ∈ markedAt F j, w v) ≤
    ∑ p ∈ P, ∑ m ∈ remainders F j, g p m := by
  rw [← sum_product']
  apply sum_le_sum_of_injOn _ encode_erasure _ hw (fun t _ _ => hg _ _)
  rintro t h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  exact mem_product.mpr ⟨hp _ hv,mem_image_of_mem remnant hv⟩

theorem weighted_layer (f : ℕ →* ℝ) (k n : ℕ) :
    (k:ℝ)*(∑ m ∈ packet n k, f m) =
    ∑ j ∈ range k, ∑ v ∈ markedAt (packet n k) j,f v.1 := by
  have h (v) (hv : v ∈ (packet n k).sigma labels) : v.2.2 ∈ range k := by
    have he := erasure (F:=packet n k) (j:=v.2.2) (v:=v) (mem_filter.mpr ⟨hv,rfl⟩)
    have h₁ := (mem_filter.mp he.1).2
    have h₂ := he.2.2.2.2.2.2
    exact mem_range.mpr (by omega)
  unfold markedAt
  rw [sum_fiberwise_of_maps_to h,sum_sigma,mul_sum]
  exact sum_congr rfl fun m h => by simp [labels_card,(mem_filter.mp h).2]

theorem log_layer (hF : ∀ n ∈ F, 0<n) (f : ℕ →* ℝ) :
    (∑ n ∈ F, log n*f n) =
    ∑ j ∈ (F.sigma labels).image (fun v => v.2.2),
      ∑ v ∈ markedAt F j,log v.2.1*f v.1 := by
  unfold markedAt
  rw [sum_fiberwise_of_maps_to (fun v hv => mem_image_of_mem
    (fun v : Mark => v.2.2) (show v ∈ F.sigma labels from hv)),sum_sigma]
  apply sum_congr rfl
  intro n h
  rw [log_identity (hF n h),sum_mul,labels,sum_sigma]
  exact sum_congr rfl fun p _ => by simp [mul_assoc]

end
end ShiftedCofactor
end
