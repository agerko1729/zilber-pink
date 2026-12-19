import ZilberPink.RiemannArithmeticProjection
import ZilberPink.RiemannArithmeticTurn
import ZilberPink.RiemannArithmeticChart

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection

open RiemannCover Function Set Filter PathCover
open scoped Topology
noncomputable section
variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} (G : M.CurveProjection P)

def planeMark (x : X) : G.planeModel.layer (G.planePoint x) := ⟨M.point x,rfl⟩

theorem mem_planeCompletion_range (x : X) (a : Completed (G.planePoint x)) :
    a ∈ (G.planeCompletion x).range ↔ G.planeModel.turn _ a (G.planeMark x) = G.planeMark x :=
  G.planeModel.mem_range_completed (M.point x) a

namespace Arithmetic
variable {G} (h : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

/-- Pointed automorphisms of the specified coordinate presentation induce
substitutions on the profinite group of the curve. -/
theorem mem_galoisGroup_of_conjugate (g : RiemannCover.galoisGroup (G.planePoint x))
    (σ : baseAut (G.planePoint x)) (he : Extends σ.val g.val)
    (e : G.planeModel.Conjugate σ.val G.planeModel) (hf : e.map (M.point x) = M.point x) :
    g ∈ h.galoisGroup hx := by
  let t := G.planeMark x
  have ht : e.lift σ.property.1 t = t := Subtype.ext hf
  intro a
  rw [mem_planeCompletion_range,mem_planeCompletion_range]
  have hu := RiemannCover.galoisAction_matches h.punctures (h.planePoint_algebraic hx) g σ he a _ _ e t
  rw [ht] at hu
  exact ⟨fun h' => e.lift_injective σ.property.1 (hu.trans (h'.trans ht.symm)),
    fun h' => hu.symm.trans ((congrArg (e.lift σ.property.1) h').trans ht)⟩

/-- The finite tuple may include equations for the marked curve and all points
of its fiber over the marked algebraic parameter. -/
theorem exists_galois_fixed [IrreducibleSpace X] :
    ∃ D : Finset Kbar, ∀ g : RiemannCover.galoisGroup (G.planePoint x), (∀ a ∈ D, g.val a = a) →
      g ∈ h.galoisGroup hx := by
  classical
  letI : ConnectedSpace G.planeModel.Ω :=
    M.connectedSpace_points_iff.mpr ⟨⟨x⟩,M.classicallyConnected⟩
  obtain ⟨D,hD,he⟩ := h.arithmetic_planeModel.finite_definition (h.planePoint_algebraic hx)
  let v (a : D) : Kbar := ⟨a.val,mem_algebraicClosure_iff.mpr (hD _ a.property)⟩
  refine ⟨Finset.univ.image v,fun g hg => ?_⟩
  let σ := extension g
  have hs (a : ℂ) (ha : a ∈ D) : σ.val a = a := by
    let t := v ⟨a,ha⟩
    have ht := hg t (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)
    exact ((extends_extension g) t).trans (congrArg Subtype.val ht)
  obtain ⟨e,hf⟩ := he σ.val σ.property.2 hs
  exact h.mem_galoisGroup_of_conjugate hx g σ (extends_extension g) e (hf (G.planeMark x))

theorem galoisAction_matches (g : h.galoisGroup hx) (σ : baseAut (G.planePoint x)) (he : Extends σ.val g.val.val)
    (a : M.LoopCompletion x) {m : ℕ} {A B : Model P m} (e : A.Conjugate σ.val B)
    (v : A.layer (G.planePoint x)) :
    e.lift σ.property.1 (A.turn _ (G.planeCompletion x a) v) =
      B.turn _ (G.planeCompletion x (h.galoisAction hx g a)) (e.lift σ.property.1 v) := by
  rw [galoisAction_val]
  exact RiemannCover.galoisAction_matches h.punctures (h.planePoint_algebraic hx) g.val σ he _ A B e v

end Arithmetic
end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection
