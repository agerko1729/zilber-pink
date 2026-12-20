import ZilberPink.BKUFieldCandidate
import ZilberPink.PeriodDomain

/-!
# The minimum filtered rank of a projector passing the finite-order test
-/

namespace ZilberPink.Coordinates.FieldProjector

open Function Set Filter
open scoped Topology
noncomputable section

open EndHodge GradingProjector
variable {B : ModelObj} {r s : ℕ} {V : Variation B.M r} {x : B.X}

variable {hb : B.M.StableOverAlgebraics} {L : B.M.ImmersedPlot (whole B.X) x s}
    (D : V.ArithmeticPatch L) (P : ProjectiveModel.FieldProjection hb L)

include P in
/-- The arithmetic envelope is locally a single plot at the given point.
A largest group on this plot supplies a persistent projector of exact rank. -/
theorem exists_minimum (V : Variation B.M r) :
    ∃ T : Candidate (B:=B) V x, T.rank = V.data.a (hb.envelope (ZilberPink.point x)) ∧
      T.Persists (hb.envelope (ZilberPink.point x)) := by
  let Y := hb.envelope (ZilberPink.point x)
  have hx : x ∈ (Y : Set B.X) := hb.le_envelope _ (mem_singleton x)
  let f := L.g ∘ P.f
  have hc : f 0 = x := by rw [show f 0 = L.g (P.f 0) from rfl,P.origin,L.center]
  have hf : B.M.Plot f := ProjectiveModel.Plot.comp_at (by simpa only [P.origin,zero_add] using L.plot) P.analytic
  have hm : ∀ᶠ t in 𝓝 0, f t ∈ V.patch x := hf.eventually_of_near (hc.symm ▸ V.openPatch x x (V.covers x))
  obtain ⟨G,hG,ht,hr⟩ := V.exists_group_on_plot (Z:=Y) hf (hm.and P.lands)
  have hg : ∀ᶠ t in 𝓝 0, grade V.weight V.label (V.H x (f t)) ∈ lieSpace hG := by
    filter_upwards [hm,ht] with t hi he
    apply lieSpace_mono (V.markedGroup_rational hi) hG (pointGroup_le _ _ _ hG he)
    exact grade_mem_lie _ _ _ (V.polarized x _ hi).basis
  have ha : GradingLie.fiber V x ∈ lieSpace hG := by
    simpa only [GradingLie.fiber,hc] using hg.self_of_nhds
  have hu := GradingLie.rational_lie hG
  have hv := GradingLie.closed_lie hG
  obtain ⟨R,_⟩ := exists_projector_lie (V.polarized x x (V.covers x)) hu hv ha
  let T : Candidate (B:=B) V x := ⟨lieSpace hG,hu,hv,ha,R⟩
  have hp : T.Persists Y := P.near ((hm.and hg).mono fun _ h => T.piece_of_grade h.1 h.2)
  rw [hc] at hr
  exact ⟨T,le_antisymm hr (T.rank_bound hx hp),hp⟩

theorem minimum_short :
    IsLeast {a : ℤ | ∃ T : Candidate (B:=B) V x, D.projectorPatch.ShortSlots P T.u ∧ T.rank = a}
      (V.data.a (hb.envelope (ZilberPink.point x))) := by
  have hx := hb.le_envelope (ZilberPink.point x) (mem_singleton x)
  obtain ⟨T,hT,he⟩ := exists_minimum P V
  refine ⟨⟨T,(D.projectorPatch.shortSlots_iff P rfl T.real).mpr he,hT⟩,?_⟩
  rintro a ⟨U,hu,rfl⟩
  exact U.rank_bound hx ((D.projectorPatch.shortSlots_iff P rfl U.real).mp hu)

end
end ZilberPink.Coordinates.FieldProjector
