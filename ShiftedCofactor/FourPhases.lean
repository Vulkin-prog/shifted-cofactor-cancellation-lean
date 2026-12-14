module

public import ShiftedCofactor.BasisData

/-! # Finite phase averaging with fourth roots of unity -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

open Real
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Finset ι} {i : ι}


def tone : Fin 4 → ℂ := ![1,Complex.I,-1,-Complex.I]

theorem tone_unit (j : Fin 4) : ‖tone j‖=1 := by
  fin_cases j <;> simp [tone]

theorem tone_rotate (j : Fin 4) : tone (j+1)=Complex.I*tone j := by
  fin_cases j <;> norm_num [tone,Fin.add_def]

def mix (u : ι → ℂ) (S : Finset ι) (φ : ι → Fin 4) :=
  ∑ k ∈ S,tone (φ k)*u k

theorem rotate_sum (hi : i ∉ S) (u : ι → ℂ) (f : ℂ → ℂ → ℝ) :
    ∑ φ : ι → Fin 4, f (mix u S φ) (Complex.I*(tone (φ i)*u i)) =
    ∑ φ : ι → Fin 4, f (mix u S φ) (tone (φ i)*u i) := by
  let e := Equiv.addRight (Pi.single i 1 : ι → Fin 4)
  refine Eq.trans ?_ (Equiv.sum_comp e (fun φ => f (mix u S φ) (tone (φ i)*u i)))
  apply sum_congr rfl
  intro φ _
  have he : mix u S (e φ)=mix u S φ := by
    apply sum_congr rfl
    intro j hj
    have hn : j≠i := ne_of_mem_of_not_mem hj hi
    change tone (φ j+(Pi.single i 1 : ι → Fin 4) j)*u j=_
    rw [Pi.single_eq_of_ne hn,add_zero]
  have hh : e φ i=φ i+1 := by
    change φ i+(Pi.single i 1 : ι → Fin 4) i=_
    rw [Pi.single_eq_same]
  rw [he,hh,tone_rotate,mul_assoc]

theorem four_rotations (hi : i ∉ S) (u : ι → ℂ)
    (f : ℂ → ℝ) (g : ℂ → ℂ → ℝ)
    (hg : ∀ x z, f (x+z)+f (x+Complex.I*z)+f (x+ -z)+f (x+ -(Complex.I*z))=4*g x z) :
    ∑ φ : ι → Fin 4, f (mix u (insert i S) φ) =
    ∑ φ : ι → Fin 4, g (mix u S φ) (tone (φ i)*u i) := by
  have h₁ := rotate_sum hi u (fun x z => f (x+z))
  have h₂ := rotate_sum hi u (fun x z => f (x+Complex.I*z))
  have h₃ := rotate_sum hi u (fun x z => f (x+ -z))
  simp only [← mul_assoc Complex.I Complex.I,Complex.I_mul_I,neg_one_mul] at h₂
  have hh := sum_congr (s₁:=univ) rfl (fun (φ : ι → Fin 4) _ =>
    hg (mix u S φ) (tone (φ i)*u i))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum] at hh
  have he (φ : ι → Fin 4) :
      mix u (insert i S) φ = mix u S φ+tone (φ i)*u i :=
    (sum_insert hi).trans (add_comm _ _)
  simp only [he]
  linarith

theorem two_average (x z : ℂ) :
    ‖x+z‖^2+‖x+Complex.I*z‖^2+‖x+ -z‖^2+‖x+ -(Complex.I*z)‖^2 =
      4*(‖x‖^2+‖z‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.I_mul_re,Complex.I_mul_im,Complex.neg_re,Complex.neg_im]
  ring

theorem four_average (x z : ℂ) :
    ‖x+z‖^4+‖x+Complex.I*z‖^4+‖x+ -z‖^4+‖x+ -(Complex.I*z)‖^4 =
      4*(‖x‖^4+4*‖x‖^2*‖z‖^2+‖z‖^4) := by
  simp only [show (4:ℕ)=2*2 from rfl,pow_mul,Complex.sq_norm,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.I_mul_re,Complex.I_mul_im,Complex.neg_re,Complex.neg_im]
  ring

end
end ShiftedCofactor
end
