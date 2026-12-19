import ZilberPink.MKLieKernel
import ZilberPink.TRProjection
import ZilberPink.SmoothRanks
import ZilberPink.SingularFlat
import ZilberPink.PolarizationSum

/-!
# A constant representation bounds the period defect from below

At a joint maximal point of a subvariety the local group
controls an entire immersed chart. The represented torus
is constant there when the target has period rank zero
on that subvariety. Strictness of the projection turns
the tangent kernel estimate into a difference of orbit ranks.
-/

namespace ZilberPink.Coordinates.Variation.LocalHodgeRepresentation

open Set Filter
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {C : Variation M s} (h : V.LocalHodgeRepresentation C) (hs : M.Smooth)
include h hs

theorem period_add_orbit_le_of_zero {Z : Subvariety X} (hp : C.data.p Z = 0) :
    V.data.p Z + C.data.a Z ≤ V.data.a Z := by
  obtain ⟨x, hx, _, hg, ha, ⟨A⟩, hmax⟩ := V.exists_joint_ranks hs (Y := Z) isClosed_empty
    (fun h' => Z.isIrreducible.1.ne_empty (subset_empty_iff.mp h'))
  obtain ⟨i, j, φ, hn⟩ := h x
  have hi := hn.self.1
  have hj := hn.self.2.1
  have hq := A.plot.eventually_of_near (A.center.symm ▸ hn)
  have hu := A.plot.eventually_of_near (A.center.symm ▸ (V.groupGerm_of_max A.toLocalPlot hi hg))
  obtain ⟨F, hF⟩ := V.transversality i _ A.g A.plot (hq.mono fun _ h' => h'.1)
  let H := V.H i ∘ A.g
  have hb : ∀ᶠ t in 𝓝 0, Polarized V.weight V.label (V.Q i) (H t) :=
    hq.mono fun _ h' => V.polarized _ _ h'.1
  have ht : ∀ᶠ t in 𝓝 0, hodgeTorus V.weight V.label (H t) ⊆ V.markedGroup i x := by
    filter_upwards [A.lands, hu] with t hv h'
    have hsub := (h' hv).2
    rw [A.center] at hsub
    exact (torus_le_pointGroup _ _ _).trans hsub
  have hf := C.eventually_step_eq_of_period_zero hp A.plot A.lands (A.center.symm ▸ hj)
  have hc : ∀ᶠ t in 𝓝 0, φ (torusOperator V.weight V.label (H t) Complex.I) =
      φ (torusOperator V.weight V.label (H 0) Complex.I) := by
    filter_upwards [hq, hf] with t hr he
    have hy := C.polarized _ _ hr.2.1
    have hx' := C.polarized _ _ hj
    rw [A.center] at he
    simp only [H, Function.comp_apply, A.center, hr.2.2.2 _ Complex.I_ne_zero, hn.self.2.2.2 _ Complex.I_ne_zero]
    exact torusOperator_eq_of_pieces_eq _ _ _ _ _ hy.basis hx'.basis (hy.piece_eq_of_step_eq hx' he) Complex.I
  have hk := hF.flagRank_le_kernel hb (V.markedGroup_rational hi) ht hn.self.2.2.1 hc
  rw [hmax _ A.toLocalPlot i hi F hF, Function.comp_apply, A.center] at hk
  have he := hn.self.projection.increment hi
  rw [ha, h.max_of_max hs hx ha] at he
  exact le_sub_iff_add_le.mp (hk.trans_eq he.symm)

theorem period_add_orbit_le (hp : C.data.p (whole X) = 0) (Z : Subvariety X) :
    V.data.p Z + C.data.a (whole X) ≤ V.data.a Z := by
  have hZ : C.data.p Z = 0 := le_antisymm ((C.period_mono (le_whole Z)).trans_eq hp) (Int.natCast_nonneg _)
  rw [← C.domain_eq_smooth hs (le_whole Z) (C.group_eq_of_period_zero_smooth hs hp (le_whole Z))]
  exact h.period_add_orbit_le_of_zero hs hZ

theorem numerical_empty (hp : C.data.p (whole X) = 0)
    (ha : V.data.a (whole X) ≤ V.data.p (whole X) + C.data.a (whole X)) :
    V.data.numerical = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro Z hz
  have h' := h.period_add_orbit_le hs hp Z
  have hlt : V.data.a Z - V.data.p Z < V.data.a (whole X) - V.data.p (whole X) := hz.2
  omega

end ZilberPink.Coordinates.Variation.LocalHodgeRepresentation
