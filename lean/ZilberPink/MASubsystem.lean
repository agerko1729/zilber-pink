import ZilberPink.MATransport
import ZilberPink.MONormalizer
import ZilberPink.AVOrthogonal

/-!
# Algebraic monodromy on a subsystem of endomorphisms

Path invariance and rationality of the matrix subspace
imply that algebraic monodromy normalizes it. Differentiating
gives the Lie bracket inclusion.
-/

namespace ZilberPink.Coordinates

open Set EndHodge

variable {r s : ℕ} {E : IntegralEmbedding (r * r) s} {U : Submodule ℂ (Mat r)}

theorem IntegralEmbedding.rational_matrixSpace (hE : E.space = subspace U) : RationalSpace U := by
  intro σ T hT
  have hv : pack T ∈ E.space := by rw [hE, mem_subspace, unpack_pack]; exact hT
  have hh := E.space_map σ hv
  change pack (T.map σ) ∈ E.space at hh
  rwa [hE, mem_subspace, unpack_pack] at hh

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {z : X}

namespace Subsystem

variable (D : V.endomorphisms.Subsystem E) (hE : E.space = subspace U)
include D hE

theorem monodromy_maps {e : RationalChange r} (he : e ∈ V.monodromyGroup z) : MapsTo e.act U U := by
  obtain ⟨γ, rfl⟩ := he
  intro T hT
  have hv : pack T ∈ E.space := by rw [hE, mem_subspace, unpack_pack]; exact hT
  have he := D.end_transport γ (E.L.mulVec (pack T))
  rw [E.project hv, unpack_pack] at he
  rw [← he]
  change E.A.mulVec _ ∈ subspace U
  rw [← hE]
  exact E.mem_space _

theorem algebraicMonodromy_le_normalizer (z : X) : V.algebraicMonodromy z ⊆ normalizer U := by
  apply matrixClosure_le _ (rational_normalizer (IntegralEmbedding.rational_matrixSpace hE))
  intro e he
  refine ⟨e.det_left_ne_zero, fun T ht => ?_⟩
  rw [Matrix.inv_eq_right_inv e.lv]
  exact D.monodromy_maps hE he ht

theorem monodromy_bracket_mem {A T : Mat r} (hA : A ∈ lie (V.algebraicMonodromy z)) (hT : T ∈ U) :
    A * T - T * A ∈ U := by
  apply commutator_mem_of_lie_normalizer _ hT
  exact lieSpace_mono (V.rational_algebraicMonodromy z) (rational_normalizer (IntegralEmbedding.rational_matrixSpace hE))
    (D.algebraicMonodromy_le_normalizer hE z) hA

end Subsystem

variable [IrreducibleSpace X] {hs : M.Smooth}

@[simp] theorem based_algebraicMonodromy (V : Variation M r) (hs : M.Smooth) (z : X) :
    (V.based hs z).algebraicMonodromy z = V.algebraicMonodromy z := by
  rw [algebraicMonodromy, based_monodromyGroup]
  rfl

namespace Subsystem

variable (D : (V.based hs z).endomorphisms.Subsystem E) (hE : E.space = subspace U)
include D hE

theorem based_monodromy_maps {e : RationalChange r} (he : e ∈ V.monodromyGroup z) : MapsTo e.act U U :=
  D.monodromy_maps (z := z) hE (by rwa [based_monodromyGroup])

theorem based_algebraicMonodromy_le_normalizer : V.algebraicMonodromy z ⊆ normalizer U := by
  simpa only [based_algebraicMonodromy] using D.algebraicMonodromy_le_normalizer hE z

theorem based_monodromy_bracket_mem {A T : Mat r} (hA : A ∈ lie (V.algebraicMonodromy z)) (hT : T ∈ U) :
    A * T - T * A ∈ U :=
  D.monodromy_bracket_mem (z := z) hE (by rwa [based_algebraicMonodromy]) hT

end Subsystem
end Variation
end ZilberPink.Coordinates
