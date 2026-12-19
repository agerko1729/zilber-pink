import ZilberPink.ArithmeticTowerMove

/-!
# One set of marked covering equations works at every embedding over the initial field
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CurveProjection.Arithmetic

open RiemannCover ZilberPink.Arithmetic Trace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

/-- Conjugate the very same presentation at either packet. The new loop test
    uses the Galois translate, including its change of basis. -/
theorem packet_cover_embeddings :
    ∃ B : IntermediateField ℚ Kbar, FiniteDimensional ℚ B ∧
      ∀ (E : IntermediateField ℚ Kbar), B ≤ E →
      ∀ (U T : Finset (M.Loops x)) (d : ℕ)
        (N : Markings (M.Loops x) (M.LoopCompletion x) U (Fin d) T (hG.galoisGroup hx))
        (p : E.fixingSubgroup →* N.kernel), N.α = hG.galoisAction hx →
        (∀ g, hG.inclusion hx (p g).val = g.val) →
      ∀ (v : N.State) (m : ℕ) (A : N.PacketField p v m),
        ∃ L : G.planeModel.Tower (M.point x), L.Realizes (N.finiteMatrices v m) ∧
          Model.Defined A.K L.u ∧ Model.Defined (M := Model.of L.A.joint) A.K L.u ∧
          ∀ (g : E.fixingSubgroup) (σ : baseAut (G.planePoint x)), Extends σ.val g.val →
            ∃ (h : Model.PointedFixed (G.planeMark x) σ) (Q : Model P L.d) (e : L.N.Conjugate σ.val Q),
              (Model.of L.A.joint).Conjugate σ.val (Model.of (L.move h e).A.joint) ∧
                (L.move h e).Realizes (N.finiteMatrices (p g • v) m) := by
  obtain ⟨B,hB,h⟩ := hG.exists_marked_field hx
  refine ⟨B,hB,fun E hE U T d N p ha hp v m A => ?_⟩
  obtain ⟨L,hL,hD,hJ⟩ := hG.packet_kernel_cover hx N p ha hp A (h A.K (hE.trans A.base))
  have he : E.fixingSubgroup ≤ RiemannCover.galoisGroup (G.planePoint x) := by
    intro g hg
    have ht : (p ⟨g,hg⟩).val.val.val = g := hp ⟨g,hg⟩
    exact ht ▸ (p ⟨g,hg⟩).val.val.property
  refine ⟨L,hL,hD,hJ,fun g σ hs => ?_⟩
  have ht := (h E hE he).pointed σ ⟨σ.property,_,g.property,hs⟩
  obtain ⟨Q,e⟩ := L.N.hasConjugates σ.val σ.property.2
  refine ⟨ht,Q,e,L.conjugate_joint ht e,hG.move_kernel_cover hx N ha L hL (p g) σ ?_ ht e⟩
  rwa [hp]

end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates
