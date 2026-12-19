import ZilberPink.ASCommute
import ZilberPink.AXDense

/-!
# Multiplicity one on the square

The loop representation is semisimple. Its commutant
is commutative by the two independent loop actions.
The same conclusion holds after dense coefficient comparison.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Arithmetic

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {hs : M.Smooth} (D : V.SquareSpan z hs)

theorem multiplicityFree : MultiplicityFree (matrixRep (D.sub.variation.monodromyMatrices ⟨z, z⟩)) :=
  D.sub.variation.multiplicityFree_monodromy (M.smooth_segre M hs hs) ⟨z, z⟩ D.commute

theorem multiplicityFree_field {G K : Type*} [Group G] [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    (σ : G →* Square K D.s) (R : D.sub.variation.monodromyGroup ⟨z, z⟩ → Square ℤ D.s)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)
    (hl : range (fun j => (R j).map (Int.castRingHom K)) ⊆ range σ)
    (hu : range σ ⊆ closure (range fun j => (R j).map (Int.castRingHom K))) :
    MultiplicityFree (matrixRep σ) :=
  D.sub.variation.multiplicityFree_dense (M.smooth_segre M hs hs) ⟨z, z⟩ D.commute σ R hR hl hu

end ZilberPink.Coordinates.Variation.SquareSpan
