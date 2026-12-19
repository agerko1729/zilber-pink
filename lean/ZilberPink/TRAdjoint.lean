import ZilberPink.ARSurjective
import ZilberPink.Adjoint

/-!
# Strictness for a regular representation

Differentiate the two actions by conjugation along group
arcs. The same interpolation coefficients select the
negative adjoint weights on both sides, even if the two
representations have different weights.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology Matrix.Norms.Elementwise

variable {r s : ℕ} {G : Set (Mat r)} {φ : Mat r → Mat s}

namespace RegularHom

theorem restrict (h : RegularHom G φ) {H : Set (Mat r)} (hl : H ⊆ G) : RegularHom H φ :=
  ⟨h.regular, h.one, fun A ha B hb => h.mul A (hl ha) B (hl hb), fun σ A ha => h.map σ A (hl ha)⟩

theorem derivative_sandwich (h : RegularHom G φ) (hG : RationalGroup G) {A B T : Mat r}
    (hA : A ∈ G) (hB : B ∈ G) (h₁ : sandwich A B 1 = 1) (hT : T ∈ lie G) :
    fderiv ℂ φ 1 (sandwich A B T) = sandwich (φ A) (φ B) (fderiv ℂ φ 1 T) := by
  obtain ⟨f, h₀, hm, hd⟩ := hT
  have hf : HasDerivAt f T 0 := by
    change HasDerivAt (fun z i j => f z i j) (fun i j => T i j) 0
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    rw [← (hd i j).2]
    exact (hd i j).1.differentiableAt.hasDerivAt
  let L := (sandwich A B).toContinuousLinearMap
  let R := (sandwich (φ A) (φ B)).toContinuousLinearMap
  have hφ : HasFDerivAt φ (fderiv ℂ φ 1) 1 := (h.analyticAt (by simp)).differentiableAt.hasFDerivAt
  have hu : HasFDerivAt φ (fderiv ℂ φ 1) ((L ∘ f) 0) := by
    change HasFDerivAt φ _ (sandwich A B (f 0))
    rwa [h₀, h₁]
  have hv : HasFDerivAt φ (fderiv ℂ φ 1) (f 0) := by rwa [h₀]
  have he : R ∘ (φ ∘ f) =ᶠ[𝓝 0] φ ∘ (L ∘ f) := by
    filter_upwards [hm] with t ht
    change φ A * φ (f t) * φ B = φ (A * f t * B)
    rw [h.mul _ (hG.mul_mem _ hA _ ht) B hB, h.mul _ hA _ ht]
  exact ((hu.comp_hasDerivAt 0 (L.hasFDerivAt.comp_hasDerivAt 0 hf)).congr_of_eventuallyEq he).unique
    (R.hasFDerivAt.comp_hasDerivAt 0 (hv.comp_hasDerivAt 0 hf))

variable {w v : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ} {B : Mat r} {C : Mat s}
    (h : RegularHom G φ) (hG : RationalGroup G) (hB : B.det ≠ 0)
    (hT : hodgeTorus w a B ⊆ G)
    (ht : ∀ z : ℂ, z ≠ 0 → φ (torusOperator w a B z) = torusOperator v b C z)

include h hG hB hT ht

theorem derivative_adjoint {X : Mat r} (hx : X ∈ lie G) {z : ℂ} (hz : z ≠ 0) :
    fderiv ℂ φ 1 (adjointAction w a B z X) = adjointAction v b C z (fderiv ℂ φ 1 X) := by
  have he := h.derivative_sandwich hG (hT (torusOperator_mem w a B hB hz))
    (hT (torusOperator_mem w a B hB (inv_ne_zero hz)))
    (adjoint_one w a B (isUnit_iff_ne_zero.mpr hB) hz) hx
  rwa [ht z hz, ht _ (inv_ne_zero hz)] at he

/-- The source can be any rational group containing this
torus. Strictness is relative to the derivative's image. -/
theorem filtered_strict (hC : C.det ≠ 0) :
    Filtered.Strict (fderiv ℂ φ 1).toLinearMap (parabolicSpace a B) (parabolicSpace b C) (lieSpace hG) := by
  obtain ⟨J⟩ := exists_weights (Fin.append a b)
  let D : Weights a := ⟨J.n, J.z, J.c, J.valid, fun i j => by
    simpa only [Fin.append_left] using J.cutoff (Fin.castAdd s i) (Fin.castAdd s j)⟩
  let H : Weights b := ⟨J.n, J.z, J.c, J.valid, fun i j => by
    simpa only [Fin.append_right] using J.cutoff (Fin.natAdd r i) (Fin.natAdd r j)⟩
  let L := (fderiv ℂ φ 1).toLinearMap
  let S := negative w B D
  let T := negative v C H
  have he (X) (hx : X ∈ lieSpace hG) : L (S X) = T (L X) := by
    simp only [S, T, negative_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (J.c i • ·) (h.derivative_adjoint hG hB hT ht hx (J.valid i))

  rw [← negative_ker (w := w) D hB, ← negative_ker (w := v) H hC]
  change (lieSpace hG ⊓ S.ker).map L = (lieSpace hG).map L ⊓ T.ker
  apply le_antisymm
  · rintro _ ⟨X, ⟨hx, hs⟩, rfl⟩
    refine ⟨⟨_, hx, rfl⟩, ?_⟩
    change T (L X) = 0
    rw [← he X hx, show S X = 0 from hs, map_zero]
  · rintro _ ⟨⟨X, hx, rfl⟩, hk⟩
    refine ⟨X - S X, ⟨(lieSpace hG).sub_mem hx (negative_mem D hB hG hT hx), ?_⟩, ?_⟩
    · change S (X - S X) = 0
      rw [map_sub, show S (S X) = S X from negative_idempotent w B D (isUnit_iff_ne_zero.mpr hB) X, sub_self]
    · rw [map_sub, he X hx, show T (L X) = 0 from hk, sub_zero]

end RegularHom
end ZilberPink.Coordinates
