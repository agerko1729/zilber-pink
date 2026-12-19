import ZilberPink.ARRegularHom
import ZilberPink.IntegralGeneric

/-!
# Algebraic closure of a rational matrix group

The closure is taken in GL. Its defining equations can
be chosen rational because the subgroup consists of
rational matrices.
-/

namespace ZilberPink.Coordinates

open Set MatrixWords

variable {r s : ℕ} {S : Set (Mat r)} {F : Mat r → Mat s} {H : Set (Mat s)}

theorem RationalGroup.mapsTo_frameClosure (hH : RationalGroup H)
    (hr : ∀ i j, FrameRegular (fun X => F X i j)) (hd : ∀ A ∈ S, A.det ≠ 0)
    (he : ∀ A ∈ frameClosure S, (F A).det ≠ 0) (h : MapsTo F S H) :
    MapsTo F (frameClosure S) H := by
  intro A hA
  refine hH.mem_of_affine ?_ (he _ hA)
  intro p hp
  exact (FrameRegular.eval_polynomial (fun ij : Fin s × Fin s => hr ij.1 ij.2) p).zero_of_mem_closure hd
    (fun _ hb => hp _ (h hb)) hA

variable (Γ : Subgroup (RationalChange r))

def matrixClosure : Set (Mat r) := frameClosure (RationalChange.l '' (Γ : Set (RationalChange r)))

theorem mem_matrixClosure {e : RationalChange r} (he : e ∈ Γ) : e.l ∈ matrixClosure Γ :=
  ⟨e.det_left_ne_zero, subset_affine _ ⟨e, he, rfl⟩⟩

theorem rational_matrixClosure : RationalGroup (matrixClosure Γ) := by
  apply RegularHom.rational_closure (S := RationalChange.l '' (Γ : Set (RationalChange r)))
  · exact ⟨1, Γ.one_mem, rfl⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩
    exact ⟨e * f, Γ.mul_mem he hf, rfl⟩
  · rintro σ _ ⟨e, he, rfl⟩
    refine ⟨e, he, ?_⟩
    ext i j
    obtain ⟨q, hq⟩ := e.l_rat i j
    change e.l i j = σ (e.l i j)
    rw [← hq, map_ratCast]

theorem matrixClosure_le {G : Set (Mat r)} (hG : RationalGroup G)
    (h : ∀ e ∈ Γ, e.l ∈ G) : matrixClosure Γ ⊆ G :=
  fun _ hA => hG.mem_of_affine (affine_mono (image_subset_iff.mpr h) hA.2) hA.1

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

/-- Full complex algebraic monodromy group in the chosen fiber. -/
def algebraicMonodromy (z : X) : Set (Mat r) := matrixClosure (V.monodromyGroup z)

theorem rational_algebraicMonodromy (z : X) : RationalGroup (V.algebraicMonodromy z) :=
  rational_matrixClosure _

end Variation
end ZilberPink.Coordinates
