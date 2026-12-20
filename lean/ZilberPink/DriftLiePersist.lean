import ZilberPink.PermutedSpinNeutral
import ZilberPink.DriftLieEnd
import ZilberPink.SpinSquareLocal
import ZilberPink.SheetDescent

/-! Persistence of real Hodge classes on a punctured line. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Filter Set Function Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r n : ℕ} {δ : ArithmeticDerivation} {F : ℂ → Mat r} {x : ℂ}

open AffineLine PlaneVariation Permuted
variable {P : Finset ℂ} {W : Variation (model P) r} {i : Space P}

theorem Permuted.AtSite.endomorphisms (h : AtSite W i F x) (hd : (F x).det ≠ 0) :
    AtSite W.endomorphisms i (EndHodge.action ∘ F) x := by
  refine ⟨h.1,h.2.1,fun p => ?_⟩
  change step (EndHodge.label W.label) (EndHodge.action (F x))⁻¹ p =
    step (EndHodge.label W.label) (EndHodge.action (W.H i (line P x))) p
  rw [←EndHodge.action_inv hd]
  exact EndHodge.step_eq (isUnit_iff_ne_zero.mp ((F x).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hd)))
    (W.polarized _ _ h.2.1).basis h.2.2 p

theorem Sample.end_site (h : Sample δ F (fun _ => 0) x) (ha : ∀ᶠ t in 𝓝 x, AtSite W i F t) :
    ∀ᶠ t in 𝓝 x, AtSite W.endomorphisms i (EndHodge.action ∘ F) t := by
  filter_upwards [ha,(continuous_id.matrix_det.continuousAt.comp h.source.continuousAt).eventually_ne h.det] with t ht hd
  exact ht.endomorphisms hd

theorem Sample.real_persists (h : Sample δ F (fun _ => 0) (coord i)) (hw : W.weight = 0)
    (ha : ∀ᶠ t in 𝓝 (coord i), AtSite W i F t) (hd : δ (coord i) ≠ 0)
    {v : Vec r} (hr : star v = v) (hv : v ∈ piece W.label (W.H i i) 0)
    (he : ∃ c : ℂ, (discrepancy δ F (fun _ => 0) (coord i)).mulVec v + δ ∘ v = c • v) :
    (model P).Near i (fun y => v ∈ piece W.label (W.H i y) 0) := by
  have hh : v ∈ step W.label (F (coord i))⁻¹ 0 := by
    rw [ha.self_of_nhds.2.2,line_coord]
    exact piece_le_step le_rfl hv
  have ht := near_coord (ha.and (h.step_germ hd he hh))
  refine ht.mono fun y hy => ?_
  have hg : AtSite W i F (coord y) := hy.1
  have hp : Polarized 0 W.label (W.Q i) (W.H i y) := hw ▸ W.polarized i y (by simpa only [line_coord] using hg.2.1)
  apply (hp.piece_zero_iff_step hr).mpr
  have hz : v ∈ step W.label (F (coord y))⁻¹ 0 := hy.2
  rwa [hg.2.2,line_coord] at hz

end
end ZilberPink.Fuchsian.SpinSquare
