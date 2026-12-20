import ZilberPink.SpectrumPullRatio
import ZilberPink.SPRegular
import Mathlib.Topology.Separation.Connected

/-!
# Dominance of a nonconstant rational substitution and its conjugates
-/

namespace ZilberPink.Fuchsian.LineSubstitution

open Coordinates AffineLine Set Function
noncomputable section

variable {P Q : Finset ℂ} (e : LineSubstitution P Q)

def onModel (x : Space P) : Space Q := of (e.value (coord x)) (e.values _ (coord_notMem x))

private def affinePolynomial (a : Polynomial ℂ) : MvPolynomial (Fin 2) ℂ :=
  Polynomial.aeval (MvPolynomial.X 1) a

private theorem eval_affinePolynomial (a : Polynomial ℂ) (z : Vec 2) :
    MvPolynomial.eval z (affinePolynomial a) = a.eval (z 1) := by
  change MvPolynomial.aeval z (Polynomial.aeval (MvPolynomial.X 1) a) = _
  rw [←Polynomial.aeval_algHom_apply,MvPolynomial.aeval_X]
  rfl

theorem regular : (model P).RegularInCharts (model Q) e.onModel := by
  intro x
  refine ⟨univ,0,0,![1,affinePolynomial e.num],![1,affinePolynomial e.den],isOpen_univ,mem_univ _,fun y _ => ?_⟩
  refine ⟨by simp,one_ne_zero,fun j => ?_⟩
  fin_cases j
  · simp
  simp [eval_affinePolynomial,onModel,value,e.nonzero _ (coord_notMem y)]

theorem dense_of_nonconstant (h : ∃ x y, e.onModel x ≠ e.onModel y) : DenseRange e.onModel := by
  letI := (model Q).t1
  rcases CofiniteTopology.isClosed_iff.mp (isClosed_closure (s:=range e.onModel)) with hh|hh
  · exact dense_iff_closure_eq.mpr hh
  obtain ⟨x,y,hxy⟩ := h
  have hn : (range e.onModel).Nontrivial := ⟨_,mem_range_self x,_,mem_range_self y,hxy⟩
  exact ((isPreconnected_range e.regular.continuous).infinite_of_nontrivial hn (hh.subset subset_closure)).elim

theorem act_dense (h : ∃ x y, e.onModel x ≠ e.onModel y) (σ : ArithmeticAut) :
    DenseRange (e.act σ).onModel := by
  apply (e.act σ).dense_of_nonconstant
  obtain ⟨x,y,hxy⟩ := h
  have hg (t : Space P) : σ (coord t) ∉ P.image σ := by
    simpa only [Finset.mem_image,σ.injective.eq_iff,exists_eq_right] using coord_notMem t
  refine ⟨of _ (hg x),of _ (hg y),fun he => ?_⟩
  have ht := congrArg coord he
  simp only [onModel,coord_of,act_value,σ.injective.eq_iff] at ht
  exact hxy (coord_injective ht)

end
end ZilberPink.Fuchsian.LineSubstitution
