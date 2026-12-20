import ZilberPink.PhysicalIndexValues
import ZilberPink.PhysicalIndexCentralizer

/-!
# Comparing boundary costs with logarithmic transport
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Coordinates HodgeMinors PlaneVariation PlaneFlag Infinitesimal LogDegree FilteredLine
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} {V : Variation M r}
    {P : Finset ℂ} {f : ℂ → X} {hf : Curve M P f} (F : (V.planeAtlas hf).Splitting)
    {N : PolMat r}

theorem codim_end (ha : Clears P 1 N (Global.connection F.frame)) (hn : Profile F.degree (P.card-1) N)
    (q : Pole P) : Scott.codim (residues P F.degree N q) = Scott.codim (V.endBasis hf q).T.l := by
  let E : Global V hf := F.frame
  cases q with
  | some p =>
    let q : Pole P := some p
    have hi : p.val ∈ V.logChart P f (.inr q) := Pole.center p.property
    have hk := frobenius_analytic (E.gauge_analytic hi)
    have hu := E.gauge_det hi
    have ht := finite_numerator ha p.property (analytic_transport hk hu) (finite_gauge (E.residue_finite p.property))
    have hp : poles (P.erase p.val) p.val ≠ 0 := (poles_ne_zero _ _).mpr (by simp)
    change Scott.codim (evaluate N p.val) = _
    rw [ht,codim_scale _ hp,transport_center,codim_conjugate _ hu,codim_scale _ (inv_ne_zero turn_ne),codim_log]
  | none =>
    let L := turn⁻¹ • (V.endBasis hf none).G.D.L
    have hk := frobenius_analytic F.regular.1
    have he : indices F.degree - transport F.K L 0 0 = top F.degree (P.card-1) N :=
      infinity_numerator ha hn (B := fun t => indices F.degree - transport F.K L 0 t)
        (analyticAt_const.sub (analytic_transport hk F.invertible))
        (scaled_leading E.residue_infinity F.scaled hk F.invertible)
    change Scott.codim (top F.degree (P.card-1) N - indices F.degree) = _
    rw [← he,sub_sub_cancel_left,← neg_one_smul ℂ,codim_scale _ (neg_ne_zero.mpr one_ne_zero),
      transport_center,codim_conjugate _ F.invertible]
    exact (codim_scale _ (inv_ne_zero turn_ne)).trans (codim_log _)

end
end ZilberPink.Fuchsian.Physical
