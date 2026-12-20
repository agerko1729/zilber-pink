import ZilberPink.PhysicalIndexLoop
import ZilberPink.PhysicalIndexRadius
import ZilberPink.ScottIndex
import ZilberPink.ZEClass

/-!
# Ordinary local monodromy of the logarithmic bundle

This comparison of centralizer dimensions uses no
arithmetic condition on the punctures or basepoint.
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Coordinates AffineLine PlaneVariation RiemannCover RiemannCover.Inertia
noncomputable section

variable {P : Finset ℂ} {r : ℕ} (V : Variation (model P) r) (x : Space P) (q : Pole P)

theorem codim_meridian {a : (model P).Loops x} (ha : Meridian (place q) (planeLoops x a)) :
    Scott.codim (V.piMatrices ((model P).point x) a) = Scott.codim (V.endBasis (line_curve P) q).T.l := by
  obtain ⟨s,hp,hs⟩ := exists_circle q ha
  obtain ⟨y,η,γ,hγ,hη⟩ := PathCover.peripheralLoop_iff.mp hp
  obtain ⟨z,hc,hn,he,ht⟩ := exists_angle q hs
  let e := classicalLine P
  let u := γ.map e.continuous
  let T := V.transportChange (η.map e.continuous)
  have hu := codim_along (V.endBasis (line_curve P) q).G u hc hn (fun t => by
    rw [Function.comp_apply,he,← hγ]
    exact (line_coord (of (γ t).val (γ t).property)).symm) ht
  change planeLoops x a = FundamentalGroup.fromPath (.mk ((η.trans γ).trans η.symm)) at hη
  rw [← planeLoops_matrix x V,hη,V.loopMatrices_path,Path.map_trans,Path.map_trans,← Path.map_symm,
    V.transportChange_trans_mul,V.transportChange_trans_mul,V.transportChange_symm]
  change Scott.codim (T⁻¹ * (V.transportChange u * T)).l = _
  rw [RationalChange.mul_l,RationalChange.mul_l,RationalChange.inv_l,← inv_eq_right_inv T.lv,← mul_assoc,
    codim_conjugate _ T.det_left_ne_zero,hu]

theorem codim_local : localCodimension V x (place q) = Scott.codim (V.endBasis (line_curve P) q).T.l :=
  codim_meridian V x q (exists_model_meridian x (place q)).choose_spec

end
end ZilberPink.Fuchsian.Physical
