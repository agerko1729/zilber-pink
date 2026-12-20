import ZilberPink.PlaneVariationAtlas
import ZilberPink.PlaneVariationMatrix

/-! The comparison matrix and the connection in a meromorphic global frame. -/

namespace ZilberPink.Coordinates.PlaneVariation

open Filter Matrix HodgeMinors
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {f : ℂ → X}

abbrev Global (V : Variation M d) (hf : Curve M P f) := (V.planeAtlas hf).Frame

namespace Global

variable {V : Variation M d} {hf : Curve M P f} (F : Global V hf)

def gauge (i : X ⊕ Pole P) (z : ℂ) := (V.logBasis hf i z)⁻¹ * F.F z

def reverse (i : X ⊕ Pole P) (z : ℂ) := (F.F z)⁻¹ * V.logBasis hf i z

def C (i : X) (z : ℂ) := (F.F z)⁻¹ * V.nativeBasis f i z

theorem C_self (z : ℂ) : F.C (f z) z = (F.F z)⁻¹ := by simp [C,Variation.nativeBasis]

theorem gauge_analytic {i : X ⊕ Pole P} {z : ℂ} (h : z ∈ V.logChart P f i) :
    AnalyticAt ℂ (F.gauge i) z := F.analytic i z h

theorem gauge_det {i : X ⊕ Pole P} {z : ℂ} (h : z ∈ V.logChart P f i) : (F.gauge i z).det ≠ 0 := by
  rw [gauge,det_mul]
  exact mul_ne_zero ((V.logBasis hf i z).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr (V.logBasis_det hf h))).ne_zero
    (F.basis z)

theorem reverse_det {i : X ⊕ Pole P} {z : ℂ} (h : z ∈ V.logChart P f i) : (F.reverse i z).det ≠ 0 := by
  rw [reverse,det_mul]
  exact mul_ne_zero ((F.F z).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr (F.basis z))).ne_zero
    (V.logBasis_det hf h)

theorem gauge_inv {i : X ⊕ Pole P} {z : ℂ} (h : z ∈ V.logChart P f i) :
    (F.gauge i z)⁻¹ = F.reverse i z := by
  rw [gauge,reverse,Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (V.logBasis_det hf h))]

theorem reverse_analytic {i : X ⊕ Pole P} {z : ℂ} (h : z ∈ V.logChart P f i) :
    AnalyticAt ℂ (F.reverse i) z :=
  ((analytic_inv_frame_at (F.gauge_det h)).comp (F.gauge_analytic h)).congr
    (((V.logChart_open hf i).eventually_mem h).mono fun _ hy => F.gauge_inv hy)

theorem C_analytic {i : X} {z : ℂ} (h : z ∈ V.nativeChart P f i) : AnalyticAt ℂ (F.C i) z :=
  F.reverse_analytic (i := .inl i) h

theorem C_det {i : X} {z : ℂ} (h : z ∈ V.nativeChart P f i) : (F.C i z).det ≠ 0 :=
  F.reverse_det (i := .inl i) h

theorem C_local {i : X ⊕ Pole P} {z : ℂ} (hz : z ∉ P) :
    F.reverse i =ᶠ[𝓝 z] fun t => F.C (f z) t * V.localBasis f (V.logBasis hf i) z t := by
  filter_upwards [hf.near hz (V.openPatch _ _ (V.covers (f z)))] with t ht
  rw [reverse,C,Variation.nativeBasis,Variation.localBasis,mul_assoc,
    nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (V.patchMatrix_det ht))]

end Global
end
end ZilberPink.Coordinates.PlaneVariation
