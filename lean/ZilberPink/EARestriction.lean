import ZilberPink.EARecover
import ZilberPink.AVVariation
import ZilberPink.ENVariation

/-!
# Detecting orbit dimensions on integral subvariations

No particular rank or decomposition into simple factors is
required. A subvariation of End containing the indicated
brackets recovers the original ranks on every subvariety.
-/

namespace ZilberPink.Coordinates

variable {r s : ℕ} {w : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ} {B : Mat r} {C : Mat s}
    {Q : Matrix (Fin r) (Fin r) ℚ} {R : Matrix (Fin s) (Fin s) ℚ}

open EndHodge

theorem EndHodge.orbit_rank_of_injection (hB : Polarized w a Q B) (hC : Polarized 0 b R C)
    (A : Matrix (Fin (r * r)) (Fin s) ℂ) (hr : ∀ σ : ℂ ≃+* ℂ, A.map σ = A)
    (hi : Function.Injective A.mulVec) (ht : WeightZeroMap A b C (label a) (action B))
    (h : ∀ X ∈ lie (pointGroup w a B), pack (X * grade w a B - grade w a B * X) ∈ A.mulVecLin.range) :
    Filtered.rank (parabolicSpace b C) (lieSpace (rational_pointGroup 0 b C hC.basis)) =
      Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis)) := by
  have hb := EndHodge.polarized hB
  obtain ⟨P, hq, hs⟩ := MTQuotient.exists_adjoint hb hC hr hi (ht _ Complex.I_ne_zero)
  apply orbit_rank_of_brackets hB.basis hC.basis (MTQuotient.compatible_of_adjoint hb hC ht hq)
  intro X hx
  obtain ⟨v, hv⟩ := h X hx
  let L := R.map (algebraMap ℚ ℂ)
  let K := A.transpose * (form Q).map (algebraMap ℚ ℂ) * A
  have hu : IsUnit K.det := MTQuotient.restricted_form_unit hb hr hi (ht _ Complex.I_ne_zero)
  refine ⟨(L⁻¹ * K).mulVec v, ?_⟩
  change P.sectionMap.mulVec _ = _
  change P.sectionMap = A * K⁻¹ * L at hs
  rw [Matrix.mulVec_mulVec, hs, ← Matrix.mul_assoc, Matrix.mul_assoc _ L, L.mul_nonsing_inv hC.form_unit,
    Matrix.mul_one, Matrix.mul_assoc, K.nonsing_inv_mul hu, Matrix.mul_one]
  exact hv

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

/-- The space contains the brackets at every point, in the
preferred local markings. -/
def CapturesBrackets (U : Submodule ℂ (Vec (r * r))) : Prop :=
  ∀ x, ∀ T ∈ V.pointLieSpace x,
    let H := grade V.weight V.label (V.H x x)
    pack (T * H - H * T) ∈ U

theorem pointOrbitRank_subsystem {E : IntegralEmbedding (r * r) s}
    (D : V.endomorphisms.Subsystem E) (h : V.CapturesBrackets E.space) (x : X) :
    D.variation.pointOrbitRank x = V.pointOrbitRank x :=
  EndHodge.orbit_rank_of_injection (V.polarized x x (V.covers x)) (D.polarized (V.covers x))
    E.A E.rational_A E.injective (D.compatible x x (V.covers x)) (h x)

theorem orbit_subsystem [IrreducibleSpace X] {E : IntegralEmbedding (r * r) s}
    (D : V.endomorphisms.Subsystem E) (h : V.CapturesBrackets E.space) (Z : Subvariety X) :
    D.variation.data.a Z = V.data.a Z := by
  have hh := D.variation.domain_isGreatest Z
  rw [funext (V.pointOrbitRank_subsystem D h)] at hh
  exact hh.unique (V.domain_isGreatest Z)

end Variation
end ZilberPink.Coordinates
