import ZilberPink.OwnEnvelopeComparison
import ZilberPink.AmplifyLine

/-!
# Why a pointwise estimate needs restrictions on the fixed part

A transcendental point of a rational line open is generic
over the algebraic numbers. Arbitrary fixed elliptic factors
allow arbitrarily large excess there as the rank varies.
-/

namespace ZilberPink.Coordinates.OwnEnvelope

open Set AffinePrincipal AffinePrincipal.Incidence
noncomputable section
variable {q : RatPol 1} {hq : q ≠ 0}

theorem envelope_of_transcendental {x : (openObj q hq).X} (ht : ¬ IsAlgebraic ℚ (vec (rationalMap 1 q) x 0)) :
    (CMSweep.stable_open q hq).envelope (point x) = whole (openObj q hq).X := by
  let B := openObj q hq
  let hb := CMSweep.stable_open q hq
  have ha : ¬ Chow.DefinedOverAlgebraics B.M.chow {x} := by
    intro hx
    apply ht
    apply algebraic_of_finite_orbit
    refine (finite_singleton (vec (rationalMap 1 q) x 0)).subset ?_
    rintro _ ⟨σ,rfl⟩
    have he : hb.act σ x = x := (hb.image_eq_of_definedOverAlgebraics hx σ).subset ⟨x,rfl,rfl⟩
    have hi := congrFun (vec_act _ _ hb σ x) 0
    rw [he] at hi
    exact hi.symm
  let Y := hb.envelope (point x)
  have he : Y ≠ point x := fun h => ha ((hb.envelope_eq_iff _).mp h)
  by_contra hn
  have hu := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (hb.le_envelope (point x)) he.symm)
  have hv := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (le_whole Y) hn)
  rw [B.point_dim] at hu
  have hd : sdim (whole B.X) = 1 := dimension _ _
  rw [hd] at hv
  change 0 < sdim Y at hu
  omega

theorem unbounded_with_constants {w : Vec 1} (hw : ¬ IsAlgebraic ℚ (w 0)) (n : ℕ) :
    ∃ (q : RatPol 1) (hq : q ≠ 0) (hx : w ∈ region (rationalMap 1 q))
      (W : WeightedVariation (openObj q hq).M 1),
      (n:ℤ) ≤ excess (CMSweep.stable_open q hq) W.V (into (rationalMap 1 q) ⟨w,hx⟩) := by
  obtain ⟨q,hq,hx,W,h⟩ := exists_amplification w (n+1)
  let B := openObj q hq
  let x : B.X := into (rationalMap 1 q) ⟨w,hx⟩
  have ht : ¬ IsAlgebraic ℚ (vec (rationalMap 1 q) x 0) := by simpa only [vec,x,back_into] using hw
  have hd : sdim (whole B.X) = 1 := dimension _ _
  refine ⟨q,hq,hx,W,?_⟩
  change (n:ℤ) ≤ excess (CMSweep.stable_open q hq) W.V x
  rw [excess,envelope_of_transcendental ht,Variation.source_defect_sdim,hd]
  change ((n+1:ℕ):ℤ) ≤ W.V.data.a (whole B.X) - W.V.pointOrbitRank x at h
  change (n:ℤ) ≤ W.V.data.a (whole B.X) - 1 - W.V.pointOrbitRank x
  omega

end
end ZilberPink.Coordinates.OwnEnvelope
