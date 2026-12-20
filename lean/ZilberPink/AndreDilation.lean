import ZilberPink.AndreFactored
import ZilberPink.TransvectionWitness

/-!
# The centered elliptic pencils, including the rational slope one half
-/

namespace ZilberPink.Legendre

open Coordinates AffineLine Set
noncomputable section

theorem Parameter.regular_toLine_of_affine {P : Finset ℂ} (A : Parameter (model P)) (u v : ℂ)
    (he : ∀ x, A.f x = u*coord x+v) : (model P).RegularInCharts PeriodSquare.L A.toLine := by
  intro x
  let p : MvPolynomial (Fin 2) ℂ := MvPolynomial.C u * MvPolynomial.X 1 + MvPolynomial.C v
  refine ⟨univ,0,0,![1,p],fun _ => 1,isOpen_univ,mem_univ _,fun y _ => ?_⟩
  refine ⟨by simp,one_ne_zero,fun j => ?_⟩
  fin_cases j
  · simp [PeriodSquare.L]
  simpa [PeriodSquare.L,p,toLine] using he y

namespace Dilation

variable {c : ℂ} (h : c ≠ 0)

theorem regular_left (c : ℂ) : (model (poles c)).RegularInCharts PeriodSquare.L (left c).toLine :=
  (left c).regular_toLine_of_affine 1 0 (by simp [left_f])

theorem regular_right : (model (poles c)).RegularInCharts PeriodSquare.L (right h).toLine := by
  apply (right h).regular_toLine_of_affine c ((1-c)/2)
  intro x
  change 1/2+c*(coord x-1/2) = c*coord x+(1-c)/2
  ring

theorem finiteOptima : (system h).FiniteOptima :=
  ModularSquare.finiteOptima (S:=slopeBase c) (left c) (right h) (regular_left c) (regular_right h)

variable (hp : c ≠ 1) (hm : c ≠ -1)
include hp hm

theorem finite_simultaneous : (Parameter.simultaneous (left c) (right h)).Finite := by
  let V := system h
  obtain ⟨Γ,hΓ,hl⟩ := V.exists_arithmeticLevel (smooth _) (center h)
  apply (finite_iff_simultaneous h hp hm hΓ hl.domain).mp
  rw [V.atypicalByDimension_eq (smooth _) hΓ hl.domain]
  exact (V.chosen_of_finiteOptima (smooth _) hΓ hl.domain (finiteOptima h)).2.1.finiteUnion

theorem moving_finiteOptima {z : Space (poles c)} (D : (system h).MonodromySplit (smooth _) z) :
    D.moving.variation.FiniteOptima := by
  have he : D.moving.variation.data.e = (system h).data.e := by
    funext Y
    change D.moving.variation.data.a Y - sdim Y = (system h).data.a Y - sdim Y
    rw [moving_orbits h hp hm D]
  intro A hA
  rw [he]
  exact finiteOptima h A hA

theorem moving_finite_with_center {z : Space (poles c)} (D : (system h).MonodromySplit (smooth _) z)
    {Γ : Subgroup (RationalChange D.s)} (hΓ : D.moving.variation.monodromyGroup z ≤ Γ)
    (hl : D.moving.variation.DomainLevel (smooth _) z Γ) :
    FiniteUnion (D.moving.variation.atypicalByDimension hΓ) ∧
      point (center h) ∈ D.moving.variation.atypicalByDimension hΓ := by
  refine ⟨?_,moving_center_atypical h hp hm D hΓ hl⟩
  rw [D.moving.variation.atypicalByDimension_eq (smooth _) hΓ hl]
  exact (D.moving.variation.chosen_of_finiteOptima (smooth _) hΓ hl (moving_finiteOptima h hp hm D)).2.1.finiteUnion

omit hp hm

/-- The simultaneous CM set at the rational slope is finite and contains the center. -/
theorem half_finite :
    let h : (1/2:ℂ) ≠ 0 := by norm_num
    (Parameter.simultaneous (left (1/2)) (right h)).Finite ∧
      center h ∈ Parameter.simultaneous (left (1/2)) (right h) := by
  let h : (1/2:ℂ) ≠ 0 := by norm_num
  refine ⟨finite_simultaneous h (by norm_num) (by norm_num),?_,?_⟩
  · rw [left_f]
    exact half_exceptional
  change (1/2:ℂ)+(1/2)*((1/2)-(1/2)) ∈ exceptional
  simpa only [sub_self,mul_zero,add_zero] using half_exceptional

end Dilation
end
end ZilberPink.Legendre
