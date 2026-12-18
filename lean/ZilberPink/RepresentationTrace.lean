import Mathlib.RepresentationTheory.Semisimple
import ZilberPink.Arithmetic
import ZilberPink.SemisimpleTrace

/-!
# Trace on the algebra spanned by a group representation

The image of the group algebra is the span of the original
operators. Semisimplicity of the representation passes to
this algebra. In characteristic zero it supplies the trace
pairing hypothesis of the arithmetic extension argument.
-/

namespace ZilberPink.Arithmetic

noncomputable section

open scoped MonoidAlgebra

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V)

/-- The image of the group algebra acting on the given space. -/
abbrev spanAlgebra : Subalgebra K (Module.End K V) := ρ.asAlgebraHom.range

/-- The same operators, now with codomain the span algebra. -/
def spanRep : G →* spanAlgebra ρ where
  toFun g := ⟨ρ g, MonoidAlgebra.of K G g, ρ.asAlgebraHom_of g⟩
  map_one' := Subtype.ext (map_one ρ)
  map_mul' g h := Subtype.ext (map_mul ρ g h)

theorem spanRep_spans : Submodule.span K (Set.range (spanRep ρ)) = ⊤ := by
  let S := Submodule.span K (Set.range (spanRep ρ))
  refine top_unique fun x hx => ?_
  clear hx
  obtain ⟨r, rfl⟩ := ρ.asAlgebraHom.rangeRestrict_surjective x
  change ρ.asAlgebraHom.rangeRestrict r ∈ S
  induction r using MonoidAlgebra.induction_on with
  | hM g => exact Submodule.subset_span ⟨g, Subtype.ext (ρ.asAlgebraHom_of g).symm⟩
  | hadd x y hx hy => rw [map_add]; exact S.add_mem hx hy
  | hsmul a x hx => rw [map_smul]; exact S.smul_mem a hx

theorem spanAlgebra_eq : (spanAlgebra ρ).toSubmodule = Submodule.span K (Set.range ρ) := by
  let j := (spanAlgebra ρ).val.toLinearMap
  have he : j '' Set.range (spanRep ρ) = Set.range ρ := (Set.range_comp j (spanRep ρ)).symm
  rw [← he, ← Submodule.map_span, spanRep_spans, Submodule.map_top]
  exact (Submodule.range_subtype _).symm

/-- The representation and its span algebra have the same invariant
subspaces. The quotient map on the acting rings is surjective. -/
theorem semisimple_spanAlgebra_iff :
    ρ.IsSemisimpleRepresentation ↔ IsSemisimpleModule (spanAlgebra ρ) V := by
  let j := ρ.asAlgebraHom.rangeRestrict.toRingHom
  haveI : RingHomSurjective j := ⟨ρ.asAlgebraHom.rangeRestrict_surjective⟩
  let f : ρ.asModule →ₛₗ[j] V :=
    { toFun := ρ.asModuleEquiv
      map_add' := ρ.asModuleEquiv.map_add
      map_smul' := ρ.asModuleEquiv_map_smul }
  refine ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.trans ?_
  have hbij : Function.Bijective f := ρ.asModuleEquiv.bijective
  let e := Submodule.orderIsoMapComapOfBijective f hbij
  simp_rw [isSemisimpleModule_iff]
  exact e.complementedLattice_iff

theorem semisimple_spanAlgebra [ρ.IsSemisimpleRepresentation] :
    IsSemisimpleModule (spanAlgebra ρ) V :=
  (semisimple_spanAlgebra_iff ρ).mp inferInstance

/-- A Zariski-dense restriction spans the same operator algebra. -/
theorem spanAlgebra_comp_of_dense {H : Type*} [Group H] (p : H →* G)
    (hd : ∀ g, InClosure K (Set.range (ρ.comp p)) (ρ g)) :
    spanAlgebra (ρ.comp p) = spanAlgebra ρ := by
  apply Subalgebra.toSubmodule_injective
  rw [spanAlgebra_eq, spanAlgebra_eq]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨h, rfl⟩
    exact ⟨p h, rfl⟩
  · rintro _ ⟨g, rfl⟩
    exact closure_mem_span (hd g)

/-- Semisimplicity of the full action passes to a dense restriction. -/
theorem semisimple_comp_of_dense [ρ.IsSemisimpleRepresentation] {H : Type*} [Group H] (p : H →* G)
    (hd : ∀ g, InClosure K (Set.range (ρ.comp p)) (ρ g)) :
    Representation.IsSemisimpleRepresentation (ρ.comp p) := by
  apply (semisimple_spanAlgebra_iff (ρ.comp p)).mpr
  rw [spanAlgebra_comp_of_dense ρ p hd]
  exact semisimple_spanAlgebra ρ

variable [CharZero K] [FiniteDimensional K V]

/-- A member of the operator span is zero if it pairs to zero
with every group element. -/
theorem trace_separates [ρ.IsSemisimpleRepresentation] {x : Module.End K V}
    (hx : x ∈ Submodule.span K (Set.range ρ))
    (hz : ∀ g, LinearMap.trace K V (x * ρ g) = 0) : x = 0 := by
  haveI := semisimple_spanAlgebra ρ
  rw [← spanAlgebra_eq] at hx
  suffices (⟨x, hx⟩ : spanAlgebra ρ) = 0 from congrArg Subtype.val this
  apply nondegenerate_of_semisimple
  intro y
  have hy : y.val ∈ Submodule.span K (Set.range ρ) := by rw [← spanAlgebra_eq]; exact y.property
  change LinearMap.trace K V (x * y.val) = 0
  generalize y.val = z at hy ⊢
  induction hy using Submodule.span_induction with
  | mem z h => obtain ⟨g, rfl⟩ := h; exact hz g
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add, map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [mul_smul_comm, map_smul, ha, smul_zero]

/-- A semisimple representation of the normal subgroup with invariant
character gives all the trace data for the action in §4.1. -/
def TraceData.ofSemisimple {N : Subgroup G} [N.Normal] (σ : Representation K N V)
    [σ.IsSemisimpleRepresentation]
    (hinv : ∀ (g : G) (n : N), LinearMap.trace K V (σ (conj N g n)) = LinearMap.trace K V (σ n)) :
    TraceData K N (spanAlgebra σ) where
  ρ := spanRep σ
  tr := (LinearMap.trace K V).comp (spanAlgebra σ).val.toLinearMap
  spans := spanRep_spans σ
  nondegenerate := by
    haveI := semisimple_spanAlgebra σ
    exact nondegenerate_of_semisimple (spanAlgebra σ)
  invariant := hinv

/-- The argument for a dense image in a group acting semisimply.
Semisimplicity is required only for the larger group. -/
def TraceData.ofDense {Γ : Type*} [Group Γ] {N : Subgroup Γ} [N.Normal]
    [ρ.IsSemisimpleRepresentation] (p : N →* G)
    (hd : ∀ g, InClosure K (Set.range (ρ.comp p)) (ρ g))
    (hinv : ∀ (g : Γ) (n : N), LinearMap.trace K V (ρ (p (conj N g n))) = LinearMap.trace K V (ρ (p n))) :
    TraceData K N (spanAlgebra (ρ.comp p)) := by
  haveI := semisimple_comp_of_dense ρ p hd
  exact TraceData.ofSemisimple (ρ.comp p) hinv

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Action of a matrix representation on column vectors. -/
def matrixRep (σ : G →* Matrix ι ι K) : Representation K G (ι → K) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp σ

/-- The matrix formulation, using the usual diagonal sum as trace. -/
theorem matrix_trace_separates (σ : G →* Matrix ι ι K)
    [(matrixRep σ).IsSemisimpleRepresentation] {x : Matrix ι ι K}
    (hx : x ∈ Submodule.span K (Set.range σ)) (hz : ∀ g, (x * σ g).trace = 0) : x = 0 := by
  let e : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K) := Matrix.toLinAlgEquiv'
  apply e.injective
  rw [map_zero]
  apply trace_separates (matrixRep σ)
  · have he : e.toLinearMap '' Set.range σ = Set.range (matrixRep σ) := (Set.range_comp e σ).symm
    rw [← he, ← Submodule.map_span]
    exact ⟨x, hx, rfl⟩
  · intro g
    change LinearMap.trace K (ι → K) (e x * e (σ g)) = 0
    rw [← map_mul]
    exact (Matrix.trace_toLin'_eq _).trans (hz g)

/-- Invariance of the matrix character suffices for the
semisimple normal subgroup representation in §4.1. -/
def TraceData.ofMatrices {N : Subgroup G} [N.Normal] (σ : N →* Matrix ι ι K)
    [(matrixRep σ).IsSemisimpleRepresentation]
    (hinv : ∀ (g : G) (n : N), (σ (conj N g n)).trace = (σ n).trace) :
    TraceData K N (spanAlgebra (matrixRep σ)) :=
  TraceData.ofSemisimple (matrixRep σ) fun g n =>
    (Matrix.trace_toLin'_eq _).trans ((hinv g n).trans (Matrix.trace_toLin'_eq _).symm)

end Matrices

end
end ZilberPink.Arithmetic
