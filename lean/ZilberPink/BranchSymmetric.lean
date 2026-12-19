import ZilberPink.BranchFrame
import ZilberPink.MomentFactors

/-! # The finite moment list of a tuple of normalized flag coordinates -/

namespace ZilberPink.Coordinates.BranchFrame

open Matrix Filter Set HodgeMinors.Relative
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r c d : ℕ} {B T S D : Mat r} (a : Fin r → ℤ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}

open ComplexGerms.MomentAlgebra

def encode (r : ℕ) := (Module.finBasis ℂ (Mat r)).equivFun.toContinuousLinearEquiv

abbrev Exponents (r c : ℕ) := Fin (Module.finrank ℂ (Mat r)) → Fin (c+1)

def count (r c : ℕ) := Module.finrank ℂ (Exponents r c → ℂ)

def entries (r c : ℕ) : (Exponents r c → ℂ) ≃L[ℂ] Vec (count r c) :=
  (Module.finBasis ℂ _).equivFun.toContinuousLinearEquiv

def monomial (c : ℕ) (A : Mat r) := entries r c (fun i => ∏ j, encode r A j ^ (i j).val)

def moments (T : Fin c → Mat r) := ∑ i, monomial c (T i)

theorem analytic_monomial (c : ℕ) (A : Mat r) : AnalyticAt ℂ (monomial c) A :=
  (entries r c).analyticAt _ |>.comp (analyticAt_pi_iff.mpr fun _ =>
    Finset.analyticAt_fun_prod _ fun j _ => (analyticAt_pi_iff.mp ((encode r).analyticAt _) j).pow _)

theorem analytic_moments {T : Fin c → E → Mat r} (hT : ∀ i, AnalyticAt ℂ (T i) x) :
    AnalyticAt ℂ (fun y => moments (fun i => T i y)) x :=
  Finset.analyticAt_fun_sum _ fun i _ => (analytic_monomial c _).comp (hT i)

theorem factors_moments {Y : Type} [TopologicalSpace Y] {x : Y} {T : Fin c → Y → Mat r}
    {f : Mat r → Vec d} {g : Y → Vec d}
    (hi : Fin c) (hT : ∀ i, ContinuousAt (T i) x) (hf : AnalyticAt ℂ f (T hi x))
    (he : ∀ i, f ∘ T i =ᶠ[𝓝 x] g) :
    ∃ h : Vec (count r c) → Vec d, AnalyticAt ℂ h (moments (fun i => T i x)) ∧
      ∀ᶠ y in 𝓝 x, h (moments (fun i => T i y)) = g y := by
  let p := fun y => moments (fun i => T i y)
  let l := encode r
  let V := fun i y => l (T i y)
  have hm : Moments V (factors p x) := by
    unfold Moments
    rw [Fintype.card_fin]
    intro b
    refine ⟨fun t => (entries r c).symm t b,analyticAt_pi_iff.mp ((entries r c).symm.analyticAt _) b,?_⟩
    exact .of_forall fun t => by simp only [Function.comp_apply,p,moments,monomial,V,l,map_sum,Finset.sum_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  have hp : ContinuousAt p x :=
    tendsto_finsetSum _ fun i _ => (analytic_monomial c _).continuousAt.comp (hT i)
  have hj (j : Fin d) : ∃ h : Vec (count r c) → ℂ, AnalyticAt ℂ h (p x) ∧ ∀ᶠ y in 𝓝 x, h (p y) = g y j := by
    obtain ⟨h,hh,heq⟩ := exists_factor_of_common_value hm hp (fun i => l.continuous.continuousAt.comp (hT i)) hi
      (A := univ) (g := fun y => g y j) ((analyticAt_pi_iff.mp hf j).comp_of_eq (l.symm.analyticAt _) (l.symm_apply_apply _))
      (fun i _ => (he i).mono fun y hy _ => by
        change f (l.symm (l (T i y))) j = g y j
        rw [l.symm_apply_apply];exact congrFun hy j)
    exact ⟨h,hh,heq.mono fun _ h => h (mem_univ _)⟩
  choose h hh heq using hj
  exact ⟨fun t i => h i t,analyticAt_pi_iff.mpr hh,(eventually_all.mpr heq).mono fun t ht => funext ht⟩

end
end ZilberPink.Coordinates.BranchFrame
