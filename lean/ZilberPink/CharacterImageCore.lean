import ZilberPink.ParameterImageLoops
import ZilberPink.CharacterImageNear

/-!
# Transferring a fixed character to a smooth open part of an algebraic image
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Equation

open Coordinates
namespace ImageCore
variable {A B : ModelObj} {f : A.X → B.X} {hf : A.M.RegularInCharts B.M f} (R : ImageCore hf)
    {W : Type} [TopologicalSpace W] (j : A.M.Points ≃ₜ W)

def into : C(R.source.B.M.Points,W) := (⟨j,j.continuous⟩ : C(A.M.Points,W)).comp R.source.regular.onPoints

theorem dense_into : DenseRange (R.into j) := j.surjective.denseRange.comp R.dense j.continuous

variable {q : ℕ} (D : Family W q) (E : Family B.M.Points q)
    (he : ∀ u, D.X (j u) = E.X (hf.onPoints u))

def imageFamily : Family R.target.B.M.Points q := E.pull R.target.regular.onPoints

include he in
theorem same : (D.pull (R.into j)).X = ((R.imageFamily E).pull R.regular.onPoints).X := by
  funext u
  exact (he _).trans (congrArg E.X (R.commutes u)).symm

variable [LocPathConnectedSpace W] {K : Type}

include he in
theorem finite_open (c : (D.sheets K).Total) (h : D.stabilizer c = ⊤)
    {N : Set (D.sheets K).Total} (hN : N ∈ 𝓝 c) :
    ∃ a : ((D.pull (R.into j)).sheets K).Total, Joined c (D.forward (R.into j) a) ∧
      D.forward (R.into j) a ∈ N ∧
      let β := (R.imageFamily E).forward R.regular.onPoints (Family.relabel (R.same j D E he) a)
      (((R.imageFamily E).sheets K).reached β β.proj).Finite := by
  letI := R.source.B.smooth.2.locPathConnected_points
  letI := R.target.B.smooth.2.locPathConnected_points
  obtain ⟨a,ha,hn,hf',_⟩ := D.finite_near_image (R.imageFamily E) (R.into j) R.regular.onPoints
    (R.same j D E he) (R.dense_into j) R.index c h hN
  exact ⟨a,ha,hn,hf'⟩

end ImageCore
end Equation
end
end ZilberPink.Energy.Characters
