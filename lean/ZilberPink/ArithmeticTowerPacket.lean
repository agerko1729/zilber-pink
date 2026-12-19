import ZilberPink.ArithmeticTowerBase
import ZilberPink.ArithmeticLevelKernel
import ZilberPink.GaloisPacketMarking

/-!
# The reduced marking field defines the kernel cover and the projection
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CurveProjection.Arithmetic

open RiemannCover ZilberPink.Arithmetic Trace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

variable {W H D T : Type} [Group W] [Fintype D] [DecidableEq D] [Fintype T]
    (N : Markings W (M.LoopCompletion x) H D T (hG.galoisGroup hx))
    {E : IntermediateField ℚ Kbar} (p : E.fixingSubgroup →* N.kernel)
    (hα : N.α = hG.galoisAction hx) (hp : ∀ g, hG.inclusion hx (p g).val = g.val)
    {v : N.State} {m : ℕ} (A : N.PacketField p v m)

include hα hp in
theorem packet_kernel_cover
    (hb : A.K.fixingSubgroup ≤ RiemannCover.galoisGroup (G.planePoint x) → Model.Defined A.K (G.planeMark x)) :
    ∃ L : G.planeModel.Tower (M.point x), L.Realizes (N.finiteMatrices v m) ∧
      Model.Defined A.K L.u ∧ Model.Defined (M := Model.of L.A.joint) A.K L.u := by
  let ρ := N.finiteMatrices v m
  have he : A.K.fixingSubgroup ≤ (hG.inclusion hx).range := by
    rw [A.fixing]
    rintro g ⟨k,_,rfl⟩
    exact ⟨(p k).val,hp k⟩
  have ht : Model.Defined A.K (G.planeMark x) := hb (by
    intro g hg
    obtain ⟨k,rfl⟩ := he hg
    exact k.val.property)
  have hs : hG.KernelStable hx ρ A.K := by
    intro g hg a
    rw [A.fixing] at hg
    obtain ⟨k,hk,he'⟩ := hg
    have hi : (p k).val = g := Subtype.ext (Subtype.ext ((hp k).trans he'))
    rw [← hi,← hα]
    exact N.level_kernel v m _ hk a
  obtain ⟨L,h,h',hj⟩ := hG.exists_kernel_cover hx ρ A.K (N.continuous_finiteMatrices v m) he hs
  exact ⟨L,h,h',hj ht⟩

end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates
