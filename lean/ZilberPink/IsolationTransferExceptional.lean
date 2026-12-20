import ZilberPink.IsolationTransferLow
import ZilberPink.IntegralCentersConclusion

/-!
# A transcendental isolated entry forces every enclosing configuration to be exceptional
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension
namespace TubeModel

variable {k n l q d : ℕ} {P : Finset ℂ} {w : ℂ} (D : Envelope P w)

open PathCover Fuchsian Fuchsian.Infinitesimal Equations.Filtered

theorem exceptional_of_entry {v : ℂ} (hv : v ∈ P) (hi : v ∈ RigidData.allEntries) (hn : ¬ IsAlgebraic ℚ v) :
    AlwaysExceptional P := by
  intro w _ D
  by_contra he
  obtain ⟨E,hE,_,_⟩ := Configuration.model_patch D.ht D.T.smooth.2 D.hj (P:=fun z => (D.F.X z).P) D.hp
    (D.T.M.value D.b)
  have h : Finset.univ.image (E.D.g E.b ∘ D.s) = P := by rw [hE];exact (D.poleTuple_image D.b).trans D.center
  obtain ⟨i,_,hi'⟩ := Finset.mem_image.mp (h.symm ▸ hv)
  change E.D.g E.b (D.s i) = v at hi'
  apply hn
  rw [← hi'] at hi ⊢
  apply isolated_scalar_on_ball E.D E.member _ hi
  rw [hE];exact he

theorem exceptional_of_isolation (hi : P ∈ isolatedConfigurations) (hn : ∃ v ∈ P, ¬ IsAlgebraic ℚ v) :
    AlwaysExceptional P := by
  obtain ⟨v,hv,hn⟩ := hn
  exact exceptional_of_entry hv (RigidData.poles_subset hi hv) hn

theorem AlgebraicIsolatedPoles_of_singletons (h : ∀ v : ℂ, ¬ AlwaysExceptional {v}) : AlgebraicIsolatedPoles := by
  intro P hP v hv
  by_contra hn
  exact h v (exceptional_of_entry (Finset.mem_singleton_self v) (RigidData.poles_subset hP hv) hn)


end TubeModel
end
end ZilberPink.Coordinates
