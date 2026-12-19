import ZilberPink.ParameterClopenCover
import ZilberPink.ParameterLocalRoot

/-!
# The component of the root cover through a prescribed point
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

open PathCover
namespace System
variable {P : Finset ℂ} {n : ℕ} (S : System P n) (b : S.graph)

theorem closed_map : IsClosedMap S.proj := closed_constant_fibers S.local_homeomorph S.fiber

theorem covering : IsCoveringMap S.proj :=
  finite_cover_of_closed S.closed_map S.local_homeomorph (fun y => (S.fiber y).1)

instance : LocPathConnectedSpace S.graph := by
  letI := (isOpen_punctured P).locPathConnectedSpace
  exact path_local S.local_homeomorph

abbrev Curve := ↥(pathComponent b)
def center : S.Curve b := ⟨b,Joined.refl b⟩
def toLine : S.Curve b → punctured P := S.proj ∘ Subtype.val
def coord : S.Curve b → Fin n → ℂ := S.coords ∘ Subtype.val

instance : PathConnectedSpace (S.Curve b) :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
instance : LocPathConnectedSpace (S.Curve b) := (IsOpen.pathComponent b).locPathConnectedSpace

theorem component : IsCoveringMap (S.toLine b) ∧
    ∀ y, (S.toLine b ⁻¹' {y}).Finite ∧ (S.toLine b ⁻¹' {y}).ncard ≤ S.order := by
  obtain ⟨hc,ht⟩ := component_cover S.closed_map S.local_homeomorph (fun y => (S.fiber y).1) b
  exact ⟨hc,fun y => ⟨(ht y).1,(ht y).2.trans_eq (S.fiber y).2⟩⟩

theorem onto : Surjective (S.toLine b) := by
  letI := pathConnected_punctured P
  intro y
  obtain ⟨γ⟩ := PathConnectedSpace.joined (S.toLine b (S.center b)) y
  let H := (S.component b).1
  let F := H.liftPath γ.toContinuousMap (S.center b) γ.source
  have ht := H.liftPath_lifts γ.toContinuousMap (S.center b) γ.source
  exact ⟨F 1,(congrFun ht 1).trans γ.target⟩

theorem analytic (x : S.Curve b) :
    ∃ g : ℂ → Fin n → ℂ, AnalyticAt ℂ g (S.toLine b x).val ∧
      ∀ᶠ y in 𝓝 x, S.coord b y = g (S.toLine b y).val := by
  obtain ⟨g,h,k⟩ := S.analytic_coords x.val
  exact ⟨g,h,(continuous_subtype_val.tendsto x).eventually k⟩

theorem order_le {d : ℕ} (hp : ∀ i, (S.p i).natDegree ≤ d) : S.order ≤ d^n := by
  simpa [order] using Finset.prod_le_prod' (s := Finset.univ) (fun i _ => hp i)

end System
end Equation
end
end ZilberPink.Energy.Characters
