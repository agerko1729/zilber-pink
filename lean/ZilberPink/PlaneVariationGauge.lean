import ZilberPink.PlaneVariationConnection
import ZilberPink.PlaneVariationResidue

/-! A gauge differential equation at each puncture. -/

namespace ZilberPink.Coordinates.PlaneVariation

open Filter Matrix HodgeMinors
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ}

namespace Pole

def rate (q : Pole P) (z : ℂ) := deriv q.param z / (turn*q.param z)

theorem rate_finite (p : {z // z ∈ P}) {z : ℂ} (hn : z ≠ p.val) :
    rate (some p) z = (z-p.val)⁻¹ * turn⁻¹ := by
  let q : Pole P := some p
  have he : q.param = fun t => (t-p.val) / q.scale := rfl
  have hd : HasDerivAt q.param (1 / q.scale) z := ((hasDerivAt_id z).sub_const p.val).div_const _
  change q.rate z = _
  rw [rate,hd.deriv,he]
  field_simp [q.scale_ne,turn_ne,sub_ne_zero.mpr hn]

theorem rate_infinity (P : Finset ℂ) {z : ℂ} (hn : z ≠ 0) :
    rate (none : Pole P) z = -z⁻¹ * turn⁻¹ := by
  let q : Pole P := none
  have he : q.param = fun t => t⁻¹ / q.scale := rfl
  have hd : HasDerivAt q.param (-(z^2)⁻¹ / q.scale) z := (hasDerivAt_inv hn).div_const _
  change q.rate z = _
  rw [rate,hd.deriv,he]
  field_simp [q.scale_ne,turn_ne,hn]

end Pole

namespace Global

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {f : ℂ → X} {V : Variation M d} {hf : Curve M P f} (F : Global V hf) {q : Pole P}

theorem gauge_equation {z : ℂ} (hz : z ∈ q.region) (hn : z ∉ P) :
    HasDerivAt (F.gauge (.inr q))
      ((q.rate z • (V.endBasis hf q).G.D.L) * F.gauge (.inr q) z - F.gauge (.inr q) z * F.connection z) z := by
  let E := V.endBasis hf q
  let B := V.localBasis f E.B z
  let C := fun t => (B t)⁻¹
  have he : B z = E.B z := V.localBasis_self ..
  have hb : (B z).det ≠ 0 := by rw [he]; exact E.det _
  have hd : HasDerivAt B (-(q.rate z) • (B z * E.G.D.L)) z := by
    rw [he]
    exact (E.connection hz hn).2
  have hc : HasDerivAt C ((q.rate z • E.G.D.L) * C z) z := by
    apply (Fuchsian.inverse_derivative hd hb).congr_deriv
    rw [neg_smul,neg_mul_neg,mul_smul_comm,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hb)]
  apply Fuchsian.horizontal_of_frames 1 (F.equation_self hn) hc (F.C_det ⟨hn,V.covers _⟩)
  filter_upwards [F.C_local (i := .inr q) hn,q.opened.eventually_mem hz] with t ht hq
  have hg := F.gauge_inv (i := .inr q) hq
  rw [ht] at hg
  rw [mul_one,show C t = (V.localBasis f (V.logBasis hf (.inr q)) z t)⁻¹ from rfl,
    ← Matrix.mul_inv_rev,← hg,nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (F.gauge_det (i := .inr q) hq))]

end Global
end
end ZilberPink.Coordinates.PlaneVariation
