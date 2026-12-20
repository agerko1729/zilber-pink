import ZilberPink.BoundaryFamilyTransport
import ZilberPink.FirstMonodromyBetti
import ZilberPink.FlatFormSteps

/-! At the central variation, any reached frame is the local
comparison followed by a rational isometry from the reference fiber. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Infinitesimal Coordinates PathCover AffineLine
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {A F : ℂ → Mat r} {x : punctured P}
    {z : ℂ} {N : Mat r}

def mark (R : Realization V A) (x : punctured P) := R.C (of x.val x.property) x.val

def form (V : Variation (model P) r) (x : punctured P) := V.Q (of x.val x.property)

theorem betti_change (R : Realization V A) (h : Reach (punctured P) A x.val (mark R x) z N)
    (hz : z ∉ P) :
    ∃ e : RationalChange r, N = R.C (of z hz) z * e.l ∧
      ∀ v u, pairing (V.Q (of z hz)) (e.l.mulVec v) (e.l.mulVec u) = pairing (form V x) v u := by
  obtain ⟨_,_,γ,f,hf,h₀,h₁⟩ := h
  have ha : AnalyticOnNhd ℂ A (punctured P) := fun _ hz => R.analytic_connection hz
  have h' : R.bettiAlong γ 0 = mark R x := by
    simp [Realization.bettiAlong,mark,RationalChange.ofLattice,LinearMap.toMatrix'_id]
  have he := congrFun ((linearTable ha).eq_of_same hf (R.bettiAlong_solves γ) (h₀.trans h'.symm)) 1
  let δ := γ.map (classicalLine P).continuous
  refine ⟨V.transportChange δ,?_,V.transportChange_isometry δ⟩
  simpa only [h₁,Realization.bettiAlong,V.transportAlong_one,γ.target] using he

theorem polar_isometry {w : ℤ} {a : Fin r → ℤ} {Q Q' : Matrix (Fin r) (Fin r) ℚ}
    (e : RationalChange r) (he : ∀ v u, pairing Q' (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    {B : Mat r} (h : B ∈ polarizedFrames w a Q') :
    e.l⁻¹ * B ∈ polarizedFrames w a Q := by
  obtain ⟨hd,C,hC,hf⟩ := h
  have h' : ∀ v u, pairing Q ((e⁻¹).l.mulVec v) ((e⁻¹).l.mulVec u) = pairing Q' v u := by
    intro v u
    rw [←he,RationalChange.inv_l,mulVec_mulVec,mulVec_mulVec,e.lv,one_mulVec,one_mulVec]
  rw [Matrix.inv_eq_right_inv e.lv,←RationalChange.inv_l]
  exact ⟨by rw [det_mul]; exact mul_ne_zero (e⁻¹).det_left_ne_zero hd,_,hC.transport_isometry e⁻¹ h',
    fun p => step_mul_congr _ (hf p)⟩

theorem central_polar {R : Realization V A} (hF : FlatForm.Adapted R F) (hz : z ∉ P)
    (hd : (F z).det ≠ 0) (h : Reach (punctured P) A x.val (mark R x) z N) :
    N⁻¹ * F z ∈ polarizedFrames V.weight V.label (form V x) := by
  let y := of z hz
  obtain ⟨e,he,hQ⟩ := betti_change R h hz
  rw [he,Matrix.mul_inv_rev,mul_assoc]
  apply polar_isometry e hQ
  have ht := (hF.flat_steps y).self_of_nhds.2
  rw [PlaneVariation.line_coord] at ht
  exact ⟨by rw [det_mul];exact mul_ne_zero (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr (R.det y))).ne_zero hd,
    _,V.polarized y y (V.covers y),ht⟩

end
end ZilberPink.Fuchsian.BoundaryFamily
