import ZilberPink.RiemannModelTopology
import ZilberPink.AAGCurveProjection

/-!
# The regular projection recovers the original finite covering map
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Sheets
variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P}
    (S : Sheets π)

open Coordinates Characters.Equation
namespace CoordinatesOn
variable {S} {n : ℕ} (F : S.CoordinatesOn n)

variable [ConnectedSpace Ω] [T2Space Ω]

def origin (x : F.Space) := F.points.symm (F.model.point x)

theorem chart (x : F.Space) : F.model.chart 0 x = Fin.cons 1 (F.pos (F.origin x)) :=
  F.chart_value (F.model.point x)

def toLine (x : F.Space) := AffineLine.of (π (F.origin x)).val (π (F.origin x)).property

theorem parameter (x : F.Space) :
    MvPolynomial.eval (F.model.chart 0 x) (MvPolynomial.X (Fin.succ 0)) = AffineLine.coord (F.toLine x) := by
  rw [MvPolynomial.eval_X,F.chart]
  rfl

theorem regular : F.model.RegularInCharts (AffineLine.model P) F.toLine := by
  intro y
  refine ⟨univ,0,0,![1,MvPolynomial.X (Fin.succ 0)],fun _ => 1,isOpen_univ,mem_univ _,?_⟩
  intro x _
  refine ⟨Principal.nonzero _ _ x,by simp,?_⟩
  intro k
  fin_cases k
  · simp
  simp only [AffineLine.chart_zero,map_one,one_ne_zero,
    ne_eq,not_false_eq_true,true_and,div_one]
  exact (F.parameter x).symm

theorem onPoints : ⇑F.regular.onPoints = AffineLine.classicalLine P ∘ π ∘ F.points.symm := rfl

theorem covering : IsCoveringMap F.regular.onPoints := by
  rw [F.onPoints]
  exact (S.cover.comp_homeomorph F.points.symm).homeomorph_comp _

theorem onto : Surjective F.regular.onPoints := by
  have hd : 0 < S.degree := by
    obtain ⟨i,_⟩ := S.list_surj (rfl : π (Classical.arbitrary Ω) = π (Classical.arbitrary Ω))
    exact (Nat.zero_le i.val).trans_lt i.isLt
  have hs : Surjective π := fun t => ⟨_,S.list_proj t ⟨0,hd⟩⟩
  rw [F.onPoints]
  exact (AffineLine.classicalLine P).surjective.comp (hs.comp F.points.symm.surjective)

theorem finite (x) : (F.regular.onPoints ⁻¹' {x}).Finite := by
  refine ((S.size ((AffineLine.classicalLine P).symm x)).1.preimage F.points.symm.injective.injOn).subset ?_
  intro u hu
  rw [F.onPoints] at hu
  exact (AffineLine.classicalLine P).injective (hu.trans ((AffineLine.classicalLine P).apply_symm_apply x).symm)

end CoordinatesOn

end Sheets

end
end ZilberPink.RiemannCover
