import ZilberPink.CuspFaceEquation
import ZilberPink.BBTSquareTarget
import ZilberPink.AffinePrincipalDimension
import ZilberPink.PeriodSquareJPolynomial
import ZilberPink.AAQBoundary

/-!
# Nonzero equations for the modular invariants of arbitrary algebraic curves
-/

namespace ZilberPink.Legendre.PeriodSquare

open Coordinates AffineLine AtInfinity Polynomial Set
noncomputable section

private theorem bivar (p : MvPolynomial (Fin 3) ℂ) :
    ∃ P : Bivar, ∀ w : Vec 2, value P (w 0) (w 1) = MvPolynomial.eval (Fin.cons 1 w) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C (C c),by simp [value]⟩
  | add p q ih ik =>
    obtain ⟨P,hP⟩ := ih
    obtain ⟨Q,hQ⟩ := ik
    exact ⟨P+Q,fun w => by rw [map_add,← hP,← hQ,value,eval₂_add]; rfl⟩
  | mul_X p i ih =>
    obtain ⟨P,hP⟩ := ih
    have ht : ∃ Q : Bivar, ∀ w : Vec 2, value Q (w 0) (w 1) = (Fin.cons 1 w : Vec 3) i := by
      fin_cases i
      · exact ⟨1,by simp [value]⟩
      · exact ⟨X,fun w => eval₂_X _ _⟩
      exact ⟨C X,fun w => by rw [value,eval₂_C]; exact eval_X⟩
    obtain ⟨Q,hQ⟩ := ht
    exact ⟨P*Q,fun w => by rw [map_mul,MvPolynomial.eval_X,← hP,← hQ,value,eval₂_mul]; rfl⟩

theorem exists_j_equation {f g : Plane → Space twice} (hf : M.RegularInCharts L f) (hg : M.RegularInCharts L g)
    {Y : Subvariety Plane} (hY : sdim Y ≤ 1) :
    ∃ P : Bivar, P ≠ 0 ∧ ∀ z ∈ (Y : Set Plane), value P (jInvariant (coord (f z))) (jInvariant (coord (g z))) = 0 := by
  let D := AffinePrincipal.obj ModularSquare.unitPolynomial one_ne_zero
  let u := fun z => ![jInvariant (coord (f z)),jInvariant (coord (g z))]
  have h : M.RegularInCharts D.M (ModularSquare.into ∘ u) := ModularSquare.regular_values hf hg
  let S := h.imageClosure Y
  have hn : ∃ x : D.X, x ∉ (S : Set D.X) := by
    by_contra! ht
    have he : S = whole D.X := le_antisymm (fun _ _ => mem_univ _) (fun x _ => ht x)
    have hd : sdim S ≤ 1 := (h.sdim_imageClosure_le _).trans hY
    have hd' : sdim (whole D.X) = 2 := AffinePrincipal.dimension _ one_ne_zero
    rw [he,hd'] at hd
    omega
  obtain ⟨x,hx⟩ := hn
  have hn' : ∃ p ∈ ModularSquare.Target.chartIdeal 0 (S : Set D.X),
      MvPolynomial.eval (ModularSquare.Target.chart 0 x) p ≠ 0 := by
    by_contra! hh
    exact hx (ProjectiveModel.mem_of_chartIdeal (AffinePrincipal.nonzero _ x) hh)
  obtain ⟨p,hp,hx⟩ := hn'
  obtain ⟨P,hP⟩ := bivar p
  refine ⟨P,?_,fun z hz => ?_⟩
  · intro he
    apply hx
    have ht := ModularSquare.target_chart (ModularSquare.Target.point x)
    change ModularSquare.Target.chart 0 x = _ at ht
    rw [ht,← hP,he,value,eval₂_zero]
  change value P (u z 0) (u z 1) = 0
  rw [hP,← ModularSquare.chart_into]
  exact (ModularSquare.Target.mem_chartIdeal _ _ _).mp hp _
    (show ModularSquare.into (u z) ∈ (S : Set D.X) from subset_closure ⟨z,hz,rfl⟩)
    (AffinePrincipal.nonzero _ _)

end
end ZilberPink.Legendre.PeriodSquare
