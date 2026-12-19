import ZilberPink.BranchFrame
import ZilberPink.QuotientMoments

/-!
# Stabilizer representatives in coordinates invariant under simultaneous change of basis

This specializes the construction in `QuotientMoments` to the explicit
normalization used for jets at varying centers.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Filter Set BranchFrame
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r k l c : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} (C : polarizedFrames w a Q)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral)

include hQ hI in
theorem exists_representatives_normalize :
    ∃ R : Representatives C Γ, ∀ e H, R.lift e H = C.val * normalize a C.val e.val.l H := by
  let K := flagStabilizer Γ C
  haveI : Finite K := finite_flagStabilizer hQ hI C
  let f := fun (e : K) => normalize a C.val e.val.l
  have ha (e : K) : AnalyticAt ℂ (f e) C.val := analytic_normalize a analyticAt_const analyticAt_const analyticAt_id
    C.property.1 e.val.det_left_ne_zero rfl
  have h₀ (e : K) : f e C.val = 1 := normalize_self a C.property.1 e.val.det_left_ne_zero
  have hf (e : K) : ∀ᶠ B in 𝓝 C, f e B.val ∈ flagSlice a (polarizedFrames w a Q) C.val ∧
      ∀ p, step a (C.val * f e B.val) p = e.val.l.mulVec '' step a B.val p := by
    filter_upwards [(continuous_subtype_val.tendsto C).eventually
      (near_normalize a C.property.1 e.val.det_left_ne_zero e.property.2)] with B h
    have hm : f e B.val ∈ slicePreimage Γ C univ univ :=
      mem_slicePreimage_of_transport hQ (B := B) (mem_univ _) e.property.1 h.1 h.2.1 h.2.2
    obtain ⟨R,_,hR⟩ := hm
    exact ⟨hR ▸ R.property.1,h.2.2⟩
  let L := LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ C.val)
  let g := fun (e : K) R => L (f e R)
  have hg (e : K) : AnalyticAt ℂ (g e) C.val := (L.analyticAt _).comp (ha e)
  have hg₀ (e : K) : g e C.val = C.val := by
    change C.val * f e C.val = C.val
    rw [h₀, mul_one]
  have ht : ∀ᶠ B in 𝓝 C, ∀ e, AnalyticAt ℂ (g e) B.val :=
    eventually_all.mpr fun e => (continuous_subtype_val.tendsto C).eventually (hg e).eventually_analyticAt
  obtain ⟨U, hU, W, hW, he⟩ := mem_nhds_prod_iff.mp (eventually_mk_eq_iff_stabilizer hQ hI C)
  obtain ⟨O, hO, ho, hc⟩ := mem_nhds_iff.mp (inter_mem (inter_mem hU hW) (ht.and (eventually_all.mpr hf)))
  refine ⟨⟨g, O, ho, hc, hg₀, fun e _ hb => (hO hb).2.1 e, ?_, ?_⟩,fun _ _ => rfl⟩
  · intro e B hb
    have hj := (hO hb).2.2 e
    let T : polarizedFrames w a Q := ⟨_, hj.1.2.2⟩
    exact ⟨T, rfl, ((mk_eq_iff Γ B T).mpr ⟨e.val, e.property.1, hj.2⟩).symm⟩
  · intro B hB D hD hm
    obtain ⟨t, ht⟩ := (he (a := (B, D)) ⟨(hO hB).1.1, (hO hD).1.2⟩).mp hm
    refine ⟨t, fun e => congrArg L ?_⟩
    have hj := (hO hD).2.2 e
    have hk := (hO hB).2.2 (e * t)
    refine LowerGauge.eq_of_lower_step_eq C.property.1 hj.1.1 hk.1.1 hj.1.2.1 hk.1.2.1 fun p => ?_
    rw [hj.2, hk.2, ht, show (e * t).val = e.val.comp t.val from rfl, RationalChange.comp_image]

end
end ZilberPink.Coordinates.PolarizedQuotient
