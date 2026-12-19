import ZilberPink.PeriodFactorParallel
import ZilberPink.GOTransport
import ZilberPink.MTDirectQuotient
import ZilberPink.HodgeStabilizer
import ZilberPink.IntegralPresentation

/-!
# Identifying period values modulo actual monodromy

In this quotient equality has a witness given by a path
in the original base. At a joint generic point this path
identifies the two transported period maps everywhere.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X T : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x y : X}

theorem monodromy_domainLevel (hs : M.Smooth) (z : X) : V.DomainLevel hs z (V.monodromyGroup z) :=
  ⟨V.preservesDomain_iff.mpr (V.monodromy_le_domainStabilizer hs z),V.integralGenericGroup_relIndex_monodromy hs z⟩

theorem actual_period_eq_iff_path (z : X) :
    V.chosenPeriodMap (z := z) le_rfl x = V.chosenPeriodMap le_rfl y ↔
      ∃ γ : Path (M.point x) (M.point y),
        V.transportChange γ ∈ integralFlagTransports V.label (V.Q x) (V.Q y) (V.H x x) (V.H y y) := by
  letI := M.pathConnected_points
  let α := PathConnectedSpace.somePath (M.point x) (M.point z)
  let β := PathConnectedSpace.somePath (M.point y) (M.point z)
  constructor
  · intro h
    rw [V.chosenPeriodMap_eq_class le_rfl α,V.chosenPeriodMap_eq_class le_rfl β,flagClass_eq_iff] at h
    obtain ⟨_,⟨δ,rfl⟩,he⟩ := h
    let γ := (α.trans δ).trans β.symm
    refine ⟨γ,V.transportChange_integral γ,V.transportChange_isometry γ,fun p => ?_⟩
    rw [show V.transportChange γ = _ from V.transportChange_trans _ _,V.transportChange_trans,
      RationalChange.comp_image,RationalChange.comp_image,← V.step_transportedFrame,← he,V.transportChange_symm]
    exact (V.transportChange β).reverse_image (V.step_transportedFrame β p).symm
  rintro ⟨γ,h⟩
  rw [V.chosenPeriodMap_eq_class le_rfl (γ.trans β),V.chosenPeriodMap_eq_class le_rfl β,flagClass_eq_iff]
  refine ⟨1,Subgroup.one_mem _,fun p => ?_⟩
  rw [PolarizedQuotient.one_step_image,V.step_transportedFrame,V.step_transportedFrame,V.transportChange_trans,
    RationalChange.comp_image,h.2.2]

variable [TopologicalSpace T] [IrreducibleSpace T] {m : ℕ} {N : ProjectiveModel T m}
    {f g : T → X} (hf : N.RegularInCharts M f) (hg : N.RegularInCharts M g)

theorem identification_of_period_eq (hs : M.Smooth) (ht : N.Smooth) (hd : DenseRange f)
    (z : X) (h : ∀ t, V.chosenPeriodMap (z := z) le_rfl (f t) = V.chosenPeriodMap le_rfl (g t)) :
    ∃ (t : T) (γ : Path (M.point (f t)) (M.point (g t))),
      V.dimPointLie (f t) = V.data.g (whole X) ∧
      (V.pullback hf).PathIdentification (V.pullback hg) t (V.transportChange γ) := by
  let P := V.pullback hf
  let Q := V.pullback hg
  let U := P.directSum Q rfl
  obtain ⟨t,ht',hm⟩ := (U.domain_isGreatest (whole T)).1
  have hP := (P.directSum_quotient_left Q rfl).max_of_max ht ht' hm
  have ha := (V.pullback_ranks hf hs (whole T)).1
  rw [hf.imageClosure_whole hd] at ha
  obtain ⟨γ,hγ⟩ := (V.actual_period_eq_iff_path z).mp (h t)
  refine ⟨t,γ,(P.group_of_max_orbit_smooth ht ht' hP).trans ha,?_⟩
  exact P.pathIdentification_of_joint_max Q ht rfl rfl (U.group_of_max_orbit_smooth ht ht' hm) hγ

end ZilberPink.Coordinates.Variation
