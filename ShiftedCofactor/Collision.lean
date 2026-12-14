module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Shells

/-! # From competing divisors to actual collisions -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

variable {D A : ℝ} {q w : Quad} {o i l : Fin 4} {τ υ : Triple}

open Real
variable {η c : ℝ} {S : Finset Quad}

variable {e : ℕ} {T : Finset (ℕ × ℕ)}

theorem in_layer (hd : 1<D) :
    d ∈ layer D k ↔ D < d ∧ (d:ℝ) ≤ 2*D ∧ order d=k := by
  rw [layer,mem_filter,mem_Ioc,Nat.floor_lt (by linarith),
    Nat.le_floor_iff (by linarith)]
  tauto

theorem comparable (hd : 1<D) (hx : d ∈ layer D k) (hy : e ∈ layer D k) :
    d < 2*e := by
  have h₁ := ((in_layer hd).mp hx).2.1
  have h₂ := ((in_layer hd).mp hy).1
  exact_mod_cast (show (d:ℝ)<2*e by linarith)

/-- A genuine collision gives a reduced exchange with coprime central
factors. Neither central factor is allowed to be one. -/
theorem exchange_factors (hd : 1<D) (hx : d ∈ layer D k)
    (hm' : 0<m) (hr : rival D k d m) :
    ∃ u x y v : ℕ, 0<u ∧ 1<x ∧ 1<y ∧ 0<v ∧ u*x=d ∧ y*v=m ∧
      x < 2*y ∧ y < 2*x ∧ order x=order y ∧ x.Coprime y := by
  obtain ⟨e,hy,he,hne⟩ := hr
  obtain ⟨hd₀,hd₁,hk⟩ := (in_layer hd).mp hx
  obtain ⟨he₀,_,hk'⟩ := (in_layer hd).mp hy
  have hd' : 0<d := Nat.cast_pos.mp (show (0:ℝ)<d by linarith)
  have he' : 0<e := Nat.cast_pos.mp (show (0:ℝ)<e by linarith)
  let u := d.gcd e
  let x := d/u
  let y := e/u
  have hu : 0<u := Nat.gcd_pos_of_pos_left e hd'
  have hx' : u*x=d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
  have hy' : u*y=e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  have hc : x.Coprime y := Nat.coprime_div_gcd_div_gcd hu
  have hxy : x < 2*y := Nat.lt_of_mul_lt_mul_left (a:=u) (by
    rw [mul_left_comm u 2,hx',hy'];exact comparable hd hx hy)
  have hyx : y < 2*x := Nat.lt_of_mul_lt_mul_left (a:=u) (by
    rw [mul_left_comm u 2,hx',hy'];exact comparable hd hy hx)
  have heq : y ≠ x := fun h => hne (hy'.symm.trans (h ▸ hx' : u*y=d))
  have hp : 1<x ∧ 1<y := by omega
  have hv : y ∣ m := by
    apply hc.symm.dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left hu).mp
    rwa [← mul_assoc,hx',hy']
  obtain ⟨v,hv⟩ := hv
  have hv' : 0<v := Nat.pos_of_dvd_of_pos (show v ∣ m by rw [hv];exact Nat.dvd_mul_left _ _) hm'
  have ho : order x=order y := by
    rw [← hx',order_mul hu (by omega)] at hk
    rw [← hy',order_mul hu (by omega)] at hk'
    omega
  exact ⟨u,x,y,v,hu,hp.1,hp.2,hv',hx',hv.symm,hxy,hyx,ho,hc⟩

/-- Insert the reduced exchange in a prescribed cofactor dyad. -/
theorem extract (hd : 1<D) (ha : 1<A) (hx : d ∈ layer D k)
    (hm : A<m ∧ (m:ℝ)≤2*A) (hreg : regular D A r η h d m)
    (hr : rival D k d m) :
    ∃ q, exchange D A r η h k q ∧ projects q=(d,m) ∧
      (q 1).Coprime (q 2) ∧ 1<q 1 := by
  obtain ⟨hd₀,hd₁,hk⟩ := (in_layer hd).mp hx
  have hm' : 0<m := Nat.cast_pos.mp (show (0:ℝ)<m by linarith [hm.1])
  obtain ⟨u,x,y,v,hu,hx₀,hy₀,hv',hx',hv,hxy,hyx,ho,hc⟩ := exchange_factors hd hx hm' hr
  have hp := And.intro hx₀ hy₀
  let q : Quad := ![u,x,y,v]
  have hq : ∀ i,0<q i := by
    intro i
    fin_cases i <;> simp [q] <;> omega
  have h₁ : leftProd q=d := hx'
  have h₂ : rightProd q=m := hv
  refine ⟨q,?_,Prod.ext h₁ h₂,hc,hp.1⟩
  unfold exchange legal
  rw [h₁,h₂]
  exact ⟨⟨hq,⟨hd₀,hd₁⟩,hm,hxy,hyx⟩,hreg,hk,ho,hp.2⟩

/-- A dyadic upper bound on the actual collision mass after deletion
of irregular pairs. There is no size constraint relating D to A. -/
theorem collisions (hc : margin r η c) (hh : 4 ≤ h) (hh' : 4 ≤ η*h)
    (hd : 1<D) (ha : 1<A)
    (ht : ∀ b ∈ T, b.1 ∈ layer D k ∧ (A<b.2 ∧ (b.2:ℝ)≤2*A) ∧
      regular D A r η h b.1 b.2 ∧ rival D k b.1 b.2) :
    weightPairs T ≤ cost r c h*baseMass D A h k := by
  have H (b) (hb : b ∈ T) :
      ∃ q, exchange D A r η h k q ∧ projects q=b := by
    obtain ⟨hx,hm,hreg,hr⟩ := ht _ hb
    obtain ⟨q,hq,he,_⟩ := extract hd ha hx hm hreg hr
    exact ⟨q,hq,he⟩
  choose! G hG hP using H
  have hi : Set.InjOn G ↑T := fun u hu v hv huv =>
    (hP u hu).symm.trans ((congrArg projects huv).trans (hP v hv))
  have hg (q) (hq : q ∈ T.image G) : exchange D A r η h k q := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
    exact hG b hb
  apply le_trans _ (all_exchanges hc hh hh' hd ha hg)
  rw [sum_image hi]
  exact le_of_eq (sum_congr rfl fun b hb => by
    obtain ⟨hu,hv⟩ := Prod.mk.inj (hP b hb)
    rw [mass,hu,hv])

end
end ShiftedCofactor
end
