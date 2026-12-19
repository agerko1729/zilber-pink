import ZilberPink.LevelReturnKernel

/-!
# Every point over the initial curve mark is defined over the level field
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Function Module Filter RiemannCover Trace GaloisPacket
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
namespace KernelAt
variable {hG hx} {H : Type} [Group H] {ρ : M.LoopCompletion x →* H} (A : hG.KernelAt hx ρ)

theorem constants_plane : A.E.fixingSubgroup ≤ RiemannCover.galoisGroup (G.planePoint x) := by
  intro g hg
  obtain ⟨t,rfl⟩ := A.constants hg
  exact t.val.property

theorem fixed_above (y : A.L.above) (σ : baseAut (G.planePoint x))
    (hσ : σ.val ∈ fixingLifts (G.planePoint x) A.E) : Model.PointedFixed y.val σ := by
  obtain ⟨e,he⟩ := A.level.pointed σ hσ
  obtain ⟨_,_,hg,hs⟩ := hσ
  obtain ⟨g,rfl⟩ := A.constants hg
  obtain ⟨a,rfl⟩ := A.L.reach_surjective y
  have hu : e.lift σ.property.1 A.L.u = A.L.u := Subtype.ext he
  have hw : e.lift σ.property.1 (A.L.reach a).val = (A.L.reach (hG.galoisAction hx g a)).val := by
    change e.lift σ.property.1 (A.L.N.turn _ (G.planeCompletion x a) A.L.u) =
      A.L.N.turn _ (G.planeCompletion x (hG.galoisAction hx g a)) A.L.u
    rw [hG.galoisAction_val]
    have ht := RiemannCover.galoisAction_matches hG.punctures (hG.planePoint_algebraic hx) g.val σ hs
      (G.planeCompletion x a) _ _ e A.L.u
    rwa [hu] at ht
  rw [(A.L.reach_eq A.realizes _ _).mpr (A.acts g hg a)] at hw
  exact ⟨e,congrArg Subtype.val hw⟩

theorem defined_above (y : A.L.above) : Model.Defined A.E y.val :=
  Model.defined_of_pointed A.E y.val hG.punctures (hG.planePoint_algebraic hx) A.constants_plane
    (A.fixed_above y)

theorem defined_arrow (B : Arrow A.L.N A.L.N) (hb : A.L.A.map (B.map A.L.u.val) = M.point x) :
    Model.Defined (M:=Model.of B.joint) A.E A.L.u := by
  let y : A.L.above := ⟨B.layer A.L.u,Subtype.ext hb⟩
  exact B.defined_joint A.L.u hG.punctures (hG.planePoint_algebraic hx) A.constants_plane A.level (A.defined_above y)

end KernelAt
end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
