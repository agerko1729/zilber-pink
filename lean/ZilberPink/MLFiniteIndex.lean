import ZilberPink.MLComponents
import ZilberPink.MLCoefficients

/-!
# Restriction to a finite-index subgroup

An arbitrary finite-index subgroup of the loop image
still acts semisimply. The trace criterion carries over
to its rational matrix realization in characteristic zero.
-/

namespace ZilberPink.Coordinates.Variation

open Set
open scoped ComplexOrder

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hle : Γ ≤ V.monodromyGroup z) (hi : Γ.relIndex (V.monodromyGroup z) ≠ 0)

include hs hle hi

theorem monodromy_complement_of_finite_index (U : Submodule ℂ (Vec r))
    (hU : ∀ e ∈ Γ, MapsTo e.l.mulVec U U) :
    ∃ W : Submodule ℂ (Vec r), IsCompl U W ∧ ∀ e ∈ Γ, MapsTo e.l.mulVec W W := by
  obtain ⟨E, hE⟩ := ComplexEmbedding.exists_space U
  let H := weilForm V.weight V.label (V.Q z) (V.H z z)
  have hH : H.PosDef := weil_posDef (V.polarized z z (V.covers z))
  have hn := V.weil_normalizes_of_finite_index (V.normalMonodromy_smooth hs z) hle hi
  refine ⟨E.perpendicular H, ?_, fun e he => ?_⟩
  · simpa only [hE] using E.isCompl_perpendicular hH
  obtain ⟨T, hT, he⟩ := V.exists_matrixClosure_adjoint hle hn he
  apply E.mapsTo_perpendicular he hH.isHermitian
  rw [hE]
  refine MatrixWords.mapsTo_of_mem_affine ?_ hT.2
  rintro _ ⟨g, hg, rfl⟩
  exact hU g hg

theorem semisimple_monodromy_of_finite_index :
    (Arithmetic.matrixRep ((V.monodromyMatrices z).comp (Subgroup.inclusion hle))).IsSemisimpleRepresentation := by
  refine ⟨fun U => ?_⟩
  obtain ⟨W, hc, hW⟩ := V.monodromy_complement_of_finite_index hs hle hi U.toSubmodule
    (fun e he _ hv => U.apply_mem_toSubmodule ⟨e, he⟩ hv)
  refine ⟨⟨W, fun e _ hv => hW e.val e.property hv⟩, ?_, ?_⟩
  · exact disjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.inf_eq_bot)
  · exact codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.sup_eq_top)

theorem monodromy_trace_field_of_finite_index (K : Type*) [Field K] [CharZero K] {J : Type*}
    (R : J → Matrix (Fin r) (Fin r) ℚ)
    (hR : range (fun j => (R j).map (algebraMap ℚ ℂ)) = RationalChange.l '' (Γ : Set (RationalChange r))) :
    Arithmetic.TraceSeparates (fun j => (R j).map (algebraMap ℚ K)) := by
  let ρ := (V.monodromyMatrices z).comp (Subgroup.inclusion hle)
  haveI : (Arithmetic.matrixRep ρ).IsSemisimpleRepresentation := V.semisimple_monodromy_of_finite_index hs hle hi
  have hρ : Arithmetic.TraceSeparates ρ := fun _ ha ht => Arithmetic.matrix_trace_separates ρ ha ht
  apply Arithmetic.traceSeparates_change_field (F := ℂ)
  apply hρ.of_span_eq
  rw [hR]
  congr 1
  ext T
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨⟨e, he⟩, rfl⟩
  · rintro ⟨⟨e, he⟩, rfl⟩
    exact ⟨e, he, rfl⟩

end ZilberPink.Coordinates.Variation
