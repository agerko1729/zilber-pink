import ZilberPink.RiemannArithmeticMarkedCurve
import ZilberPink.CharacterComposite
import ZilberPink.CoverFiberInjection
import ZilberPink.RiemannMonodromyModel

/-!
# Monodromy of a composite covering at the marked fiber
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Model
open Trace

variable {P : Finset ℂ} {n : ℕ} (M : Model P n) (x : M.Ω)

abbrev fundamental := Completion (FundamentalGroup M.Ω x)
abbrev projection := completedMap (M.planeLoops x)
def mark : M.layer (M.π x) := ⟨x,rfl⟩

theorem projection_inj : Injective (M.projection x) :=
  completedMap_injective_of_finiteIndex _ (M.S.cover.injective_path_homotopic_map x x)
    (finite_index_of_finite_fiber M.S.cover x (M.S.size _).1)

variable {Y : Type} [TopologicalSpace Y] (f : Y → M.Ω) (hf : IsCoveringMap f) (y : Y)
    [T2Space Y] (S : Sheets (M.π ∘ f)) {d : ℕ} (L : S.CoordinatesOn d)

theorem composite_fix (a : FundamentalGroup M.Ω (f y)) :
    (of L).permutes _ (M.planeLoops (f y) a) ((of L).mark y) = (of L).mark y ↔
      hf.monodromy a.toPath ⟨y,rfl⟩ = ⟨y,rfl⟩ := by
  let u : C(Y,M.Ω) := ⟨f,hf.continuous⟩
  let p : C(M.Ω,punctured P) := ⟨M.π,M.S.cover.continuous⟩
  let j := FundamentalGroup.map p (f y)
  have hj : Injective j := M.S.cover.injective_path_homotopic_map (f y) (f y)
  have h₁ : j a ∈ (FundamentalGroup.map (p.comp u) y).range ↔
      (of L).permutes _ (M.planeLoops (f y) a) ((of L).mark y) = (of L).mark y := by
    rw [show (FundamentalGroup.map (p.comp u) y).range = _ from range_stabilizer S.cover y]
    rfl
  have h₂ : a ∈ (FundamentalGroup.map u y).range ↔ hf.monodromy a.toPath ⟨y,rfl⟩ = ⟨y,rfl⟩ := by
    rw [show (FundamentalGroup.map u y).range = _ from range_stabilizer hf y]
    rfl
  rw [← h₁,← h₂,loops_comp]
  exact ⟨fun ⟨b,hb⟩ => ⟨b,hj hb⟩,fun ⟨b,hb⟩ => ⟨b,congrArg j hb⟩⟩

end Model

end
end ZilberPink.RiemannCover
