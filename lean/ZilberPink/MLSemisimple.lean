import ZilberPink.MLSpan
import ZilberPink.MLAdjoint
import ZilberPink.MLOrthogonal
import ZilberPink.RepresentationTrace

/-!
# Semisimplicity of complex monodromy

An invariant subspace stays invariant under algebraic
monodromy. Normalization by the generic group then makes
the Weil orthogonal complement invariant under every loop.
The trace pairing on the complex span is nondegenerate.
-/

namespace ZilberPink.Coordinates.Variation

open Set
open scoped ComplexOrder

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {z : X}

theorem mapsTo_of_algebraicMonodromy {U : Submodule ℂ (Vec r)}
    (hU : ∀ e ∈ V.monodromyGroup z, MapsTo e.l.mulVec U U) {T : Mat r} (hT : T ∈ V.algebraicMonodromy z) :
    MapsTo T.mulVec U U := by
  refine MatrixWords.mapsTo_of_mem_affine ?_ hT.2
  rintro _ ⟨e, he, rfl⟩
  exact hU e he

theorem exists_monodromy_complement (h : V.NormalMonodromy z) (U : Submodule ℂ (Vec r))
    (hU : ∀ e ∈ V.monodromyGroup z, MapsTo e.l.mulVec U U) :
    ∃ W : Submodule ℂ (Vec r), IsCompl U W ∧ ∀ e ∈ V.monodromyGroup z, MapsTo e.l.mulVec W W := by
  obtain ⟨E, hE⟩ := ComplexEmbedding.exists_space U
  let H := weilForm V.weight V.label (V.Q z) (V.H z z)
  have hH : H.PosDef := weil_posDef (V.polarized z z (V.covers z))
  refine ⟨E.perpendicular H, ?_, fun e he => ?_⟩
  · simpa only [hE] using E.isCompl_perpendicular hH
  obtain ⟨T, hT, he⟩ := V.exists_monodromy_adjoint h he
  apply E.mapsTo_perpendicular he hH.isHermitian
  rw [hE]
  exact V.mapsTo_of_algebraicMonodromy hU hT

/-- The complex matrix representation of the loop image. -/
noncomputable def monodromyMatrices (z : X) : V.monodromyGroup z →* Mat r where
  toFun e := e.val.l
  map_one' := rfl
  map_mul' _ _ := rfl

theorem range_monodromyMatrices (z : X) : range (V.monodromyMatrices z) =
    RationalChange.l '' (V.monodromyGroup z : Set (RationalChange r)) := by
  ext T
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩
    exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨⟨e, he⟩, rfl⟩

theorem semisimple_monodromy_of_normal (h : V.NormalMonodromy z) :
    (Arithmetic.matrixRep (V.monodromyMatrices z)).IsSemisimpleRepresentation := by
  refine ⟨fun U => ?_⟩
  obtain ⟨W, hc, hW⟩ := V.exists_monodromy_complement h U.toSubmodule
    (fun e he _ hv => U.apply_mem_toSubmodule ⟨e, he⟩ hv)
  refine ⟨⟨W, fun e _ hv => hW e.val e.property hv⟩, ?_, ?_⟩
  · exact disjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.inf_eq_bot)
  · exact codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.sup_eq_top)

theorem monodromy_trace_separates_of_normal (h : V.NormalMonodromy z) {A : Mat r}
    (ha : A ∈ Submodule.span ℂ (RationalChange.l '' (V.monodromyGroup z : Set (RationalChange r))))
    (ht : ∀ e ∈ V.monodromyGroup z, (A * e.l).trace = 0) : A = 0 := by
  haveI := V.semisimple_monodromy_of_normal h
  rw [← V.range_monodromyMatrices z] at ha
  exact Arithmetic.matrix_trace_separates (V.monodromyMatrices z) ha (fun e => ht e.val e.property)

end ZilberPink.Coordinates.Variation
