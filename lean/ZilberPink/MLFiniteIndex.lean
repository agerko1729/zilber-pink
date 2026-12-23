import ZilberPink.LocalLieExp
import ZilberPink.MONormal
import Mathlib.Topology.LocallyConstant.Basic
import ZilberPink.MLCoefficients

/-!
# Restriction to a finite-index subgroup

An arbitrary finite-index subgroup of the loop image
still acts semisimply. The trace criterion carries over
to its rational matrix realization in characteristic zero.
-/

/-!
## Finite-index monodromy and the Weil operator

Algebraic subgroups with the same Lie algebra agree
near the identity. Conjugation along the Hodge circle
therefore preserves the closure of every finite-index
subgroup of the loop image.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology

variable {r : ℕ} {G H : Set (Mat r)}

theorem RationalGroup.mem_iff_of_preconnected (hG : RationalGroup G) (hH : RationalGroup H)
    (h : lie H ⊆ lie G) {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {f : Y → Mat r} (hc : Continuous f) (hf : ∀ x, f x ∈ H) (x y : Y) : f x ∈ G ↔ f y ∈ G := by
  have he : ∀ᶠ T in 𝓝 (1 : Mat r), T ∈ H → T ∈ G := by
    filter_upwards [hH.eventually_exp univ_mem] with T ht hT
    obtain ⟨X, _, rfl⟩ := ht hT
    exact hG.exp_mem (h X.property)
  have hm : IsLocallyConstant (fun t => f t ∈ G) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    have hu := isUnit_iff_ne_zero.mpr (hH.det_ne (hf t))
    have hh : Tendsto (fun s => f s * (f t)⁻¹) (𝓝 t) (𝓝 1) := by
      rw [← (f t).mul_nonsing_inv hu]
      exact (hc.mul continuous_const).tendsto t
    filter_upwards [hh.eventually he] with s hs
    have ht := hs (hH.mul_mem _ (hf s) _ (hH.inv_mem (hf t)))
    apply propext
    constructor
    · intro ha
      have he := hG.mul_mem _ (hG.inv_mem ht) _ ha
      rwa [Matrix.mul_inv_rev, (f t).nonsing_inv_nonsing_inv hu, mul_assoc,
        (f s).nonsing_inv_mul (isUnit_iff_ne_zero.mpr (hH.det_ne (hf s))), mul_one] at he
    · intro ha
      have he := hG.mul_mem _ ht _ ha
      rwa [mul_assoc, (f t).nonsing_inv_mul hu, mul_one] at he
  exact iff_of_eq (hm.apply_eq_of_preconnectedSpace x y)

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {z : X} {Γ : Subgroup (RationalChange r)}

theorem weil_normalizes_of_finite_index (h : V.NormalMonodromy z) (hle : Γ ≤ V.monodromyGroup z)
    (hi : Γ.relIndex (V.monodromyGroup z) ≠ 0) :
    torusOperator V.weight V.label (V.H z z) Complex.I ∈ groupNormalizer (matrixClosure Γ) := by
  let C := torusOperator V.weight V.label (V.H z z)
  have hB := (V.polarized z z (V.covers z)).basis
  have hc (t : ℂ) (ht : t ≠ 0) : C t ∈ groupNormalizer (V.algebraicMonodromy z) :=
    h (V.torus_subset_genericGroup z (torusOperator_mem _ _ _ hB ht))
  refine mem_groupNormalizer_matrixClosure Γ (hc _ Complex.I_ne_zero).1 fun e he => ?_
  let S := {t : ℂ | ‖t‖ = 1}
  have hn : ∀ t ∈ S, t ≠ 0 := by rintro _ ht rfl; simp [S] at ht
  letI : PreconnectedSpace S := Subtype.preconnectedSpace (by
    rw [show S = Metric.sphere 0 1 by ext; simp [S]]
    exact isPreconnected_sphere (by simp) _ _)
  let f := fun t : S => C t.val * e.l * C t.val⁻¹
  have hC : ContinuousOn C S := continuousOn_pi.mpr fun i =>
    continuousOn_pi.mpr (torusOperator_continuousOn _ _ _ hn i)
  have hCi := hC.comp (continuousOn_id.inv₀ hn) (show MapsTo (fun t : ℂ => t⁻¹) S S from fun _ ht => by simpa [S] using ht)
  have hf : Continuous f := (hC.restrict.mul continuous_const).mul hCi.restrict
  have hm (t : S) : f t ∈ V.algebraicMonodromy z := by
    have hh := (hc t.val (hn _ t.property)).2 _ (mem_matrixClosure _ (hle he))
    rwa [show (C t.val)⁻¹ = C t.val⁻¹ from torusOperator_inverse _ _ hB (hn _ t.property)] at hh
  have hl := (lie_matrixClosure_eq hle hi).ge
  have hh := (rational_matrixClosure Γ).mem_iff_of_preconnected (V.rational_algebraicMonodromy z) hl hf hm
    (⟨Complex.I, Complex.norm_I⟩ : S) (⟨1, norm_one⟩ : S)
  rw [torusOperator_inverse _ _ hB Complex.I_ne_zero]
  apply hh.mpr
  simpa only [f, C, inv_one, torusOperator_one _ _ _ hB, one_mul, mul_one] using mem_matrixClosure Γ he

end Variation
end ZilberPink.Coordinates

/-! ## Semisimplicity and the trace field -/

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
