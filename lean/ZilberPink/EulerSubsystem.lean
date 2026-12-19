import ZilberPink.EulerBased
import ZilberPink.YRFrozenFiltration

/-!
# Restriction to a subsystem preserved by the comparison
-/

namespace ZilberPink.Fuchsian

open Set Filter Coordinates AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r s : ℕ}

def compress (E : IntegralEmbedding r s) : Mat r →ₗ[ℂ] Mat s where
  toFun T := E.L * T * E.A
  map_add' _ _ := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul,Matrix.smul_mul];rfl

theorem compress_mul (E : IntegralEmbedding r s) (T : Mat r) {U : Mat r}
    (hu : MapsTo U.mulVec E.space E.space) : compress E (T*U) = compress E T * compress E U := by
  change E.L * (T * U) * E.A = E.L * T * E.A * (E.L * U * E.A)
  rw [Matrix.mul_assoc (E.L*T),E.induce hu,← Matrix.mul_assoc,← Matrix.mul_assoc]

namespace Realization

variable {P : Finset ℂ} {V : Variation (model P) r} {A : ℂ → Mat r}
    (C : Realization V A) {E : IntegralEmbedding r s} (D : V.Subsystem E)

def Preserves (E : IntegralEmbedding r s) : Prop :=
  ∀ x, MapsTo (C.C x (coord x)).mulVec E.space E.space

def subsystem (h : C.Preserves E) : Realization D.variation (compress E ∘ A) where
  C x t := compress E (C.C x t)
  det x := E.induced_det_ne (C.det x) (h x)
  equation x := by
    have hh := (LinearMap.toContinuousLinearMap (compress E)).hasFDerivAt.comp_hasDerivAt _ (C.equation x)
    change HasDerivAt _ (compress E (A (coord x) * C.C x (coord x))) _ at hh
    rw [compress_mul _ _ (h x)] at hh
    exact hh
  overlap x := by
    refine (C.overlap x).mono fun y hh hy => ?_
    change _ * (D.change y x y).map (Int.castRingHom ℂ) = _
    rw [D.change_map (V.covers y) hy]
    change _ * compress E (V.transition (V.covers y) hy).l = _
    rw [← compress_mul _ _ (D.invariant _ _ _ _ _),hh hy]

theorem mem_filtration (x : Space P) (p : ℤ) (v : Vec r) :
    (C.C x (coord x)).mulVec v ∈ C.filtration x p ↔ v ∈ step V.label (V.H x x) p := by
  have hi := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (C.det x)))
  constructor
  · rintro ⟨u,hu,he⟩
    exact hi he ▸ hu
  · exact fun hv => ⟨v,hv,rfl⟩

theorem subsystem_filtration (h : C.Preserves E) (x : Space P) (p : ℤ) :
    (C.subsystem D h).filtration x p = E.A.mulVec ⁻¹' C.filtration x p := by
  let B := C.subsystem D h
  ext w
  obtain ⟨v,rfl⟩ := B.surjective x w
  have he : E.A * B.C x (coord x) = C.C x (coord x) * E.A := E.induce (h x)
  rw [B.mem_filtration,mem_preimage,Matrix.mulVec_mulVec,he,← Matrix.mulVec_mulVec,C.mem_filtration]
  exact (WeightZeroMap.injective_step_iff (D.compatible _ _ (V.covers x)) (D.basis _ _ (V.covers x))
    (V.polarized _ _ (V.covers x)).basis E.injective p v).symm

end Realization
end
end ZilberPink.Fuchsian
