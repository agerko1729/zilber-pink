import ZilberPink.YRAnalytic
import ZilberPink.YRClosure
import ZilberPink.PathContinuation
import ZilberPink.MarkedImage

/-!
# Flat complex endomorphisms preserving a flag germ

The flag identity continues along every path on a
smooth base. The operator at the end is conjugated
by the actual transport of the integral variation.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set unitInterval PairedFlags
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {i j x y : X}

def FlatFlagGerm (i x : X) (D : Mat r) : Prop :=
  M.Near x fun y => D ∈ parabolic V.label (V.H i y)

theorem flatFlagGerm_iff (i x : X) (D : Mat r) :
    V.FlatFlagGerm i x D ↔ FlagGerm V.label (V.H i ∘ M.value) D (M.point x) :=
  (M.eventually_point_iff x (fun y => D ∈ parabolic V.label (V.H i (M.value y)))).symm

theorem flagAnalyticAt_plot {d : ℕ} (P : M.LocalPlot univ x d) (hi : x ∈ V.patch i) :
    FlagAnalyticAt V.label (V.H i ∘ M.value) (M.point x) := by
  have hm := P.plot.eventually_of_near (P.center.symm ▸ V.openPatch i x hi)
  obtain ⟨B,hB⟩ := V.transversality i d P.g P.plot hm
  refine ⟨d, M.point ∘ P.g, B, congrArg M.point P.center, ?_, ?_, hB.analytic, hB.flags⟩
  · intro U hU
    exact (M.eventually_point_iff x (· ∈ U)).mpr (P.near_of_eventually hU)
  filter_upwards [P.plot.eventually_plot] with t ht
  have hsub : ContinuousAt (fun z : Vec d => z - t) t := continuousAt_id.sub continuousAt_const
  simpa only [Function.comp_def, add_sub_cancel] using ht.continuousAt_point.comp_of_eq hsub (sub_self t)

theorem near_flatFlagGerm_iff {d : ℕ} (P : M.LocalPlot univ x d) (hi : x ∈ V.patch i) (D : Mat r) :
    M.Near x (fun y => V.FlatFlagGerm i y D ↔ V.FlatFlagGerm i x D) := by
  have h := (M.eventually_point_iff x _).mp ((V.flagAnalyticAt_plot P hi).near_iff D)
  exact h.mono fun y hy => (V.flatFlagGerm_iff _ _ _).trans (hy.trans (V.flatFlagGerm_iff _ _ _).symm)

theorem flatFlagGerm_transition (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) (D : Mat r) :
    V.FlatFlagGerm i x ((V.transition hi hj).act D) ↔ V.FlatFlagGerm j x D := by
  have hg := ((V.openPatch i x hi).and (V.openPatch j x hj)).and (V.locallyConstant i j x hi hj)
  have he : M.Near x (fun y => (V.transition hi hj).act D ∈ parabolic V.label (V.H i y) ↔
      D ∈ parabolic V.label (V.H j y)) := by
    apply hg.mono
    rintro y ⟨⟨hyi,hyj⟩,he⟩
    have eq : V.transition hyi hyj = V.transition hi hj :=
      RationalChange.eq_of_left_eq (congrArg (fun A => A.map (Int.castRingHom ℂ)) he)
    rw [← eq]
    let e := V.transition hyi hyj
    refine ⟨fun h => ?_, fun h => e.maps_parabolic (V.transition_step hyi hyj) h⟩
    have hu := e.reverse.maps_parabolic (fun p => e.reverse_image (V.transition_step hyi hyj p)) h
    rwa [e.reverse_act] at hu
  exact ⟨fun h => (he.and h).mono fun _ hy => hy.1.mp hy.2, fun h => (he.and h).mono fun _ hy => hy.1.mpr hy.2⟩

variable [IrreducibleSpace X] (hs : M.Smooth)

include hs

theorem flatFlagGerm_along (γ : Path (M.point x) (M.point y)) (D : Mat r) :
    V.FlatFlagGerm x x D ↔ V.FlatFlagGerm y y ((V.transportChange γ).act D) := by
  let a := fun t : I => M.value (γ t)
  let F := fun t => (V.transportAlong γ t).act D
  let P := fun t => V.FlatFlagGerm (a t) (a t) (F t)
  have hl : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).mpr fun t => ?_
    obtain ⟨A⟩ := hs.2.exists_local_plot (a t)
    have hn := V.near_flatFlagGerm_iff A (V.covers (a t)) (F t)
    have hh : ∀ᶠ z in 𝓝 (γ t), V.FlatFlagGerm (a t) (M.value z) (F t) ↔ P t :=
      (M.eventually_point_iff (a t) _).mpr hn
    filter_upwards [V.transportAlong_near γ t, (γ.continuous.tendsto t).eventually hh] with u hu hy
    obtain ⟨hp,he⟩ := hu
    have he' : (V.transition hp (V.covers (a u))).act (F u) = F t := by
      unfold F
      rw [← RationalChange.comp_act, he]
    have hg := V.flatFlagGerm_transition hp (V.covers (a u)) (F u)
    rw [he'] at hg
    exact propext (hg.symm.trans hy)
  have hp := hl.apply_eq_of_preconnectedSpace 0 1
  simp only [P, a, F, Path.source, Path.target, ProjectiveModel.value_point, transportAlong_zero,
    transportAlong_one, RationalChange.ofLattice_refl_act] at hp
  exact iff_of_eq hp

theorem conjugate_parabolic_of_flatFlagGerm {D : Mat r} (h : V.FlatFlagGerm x x D)
    {A : Mat r} (ha : A ∈ V.algebraicMonodromy x) : A * D * A⁻¹ ∈ parabolic V.label (V.H x x) := by
  intro p
  apply MatrixWords.conjugate_mapsTo_of_frameClosure (F := stepSpace V.label (V.H x x) p) _ _ ha
  · rintro _ ⟨e,_,rfl⟩
    exact e.det_left_ne_zero
  rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
  have ht := ProjectiveModel.Near.self ((V.flatFlagGerm_along hs γ D).mp h)
  rw [Matrix.inv_eq_right_inv (V.transportChange γ).lv]
  exact ht p

end ZilberPink.Coordinates.Variation
