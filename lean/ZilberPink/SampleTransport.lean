import ZilberPink.SmoothGroupPath
import ZilberPink.PathContinuation

/-!
# Paths from a sample to a generic marking

For a singular subvariety the transported generic group need
only control relative germs accumulating at the sample. There
is such a path to any prescribed maximal point. Every path
along which the subvariety has local parametrizations qualifies.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r) {Z : Subvariety X} {x y : X}

/-- In the marking at the sample, the inverse transport of the
target group bounds the groups on relative germs arbitrarily
close to the sample. The path stays inside the subvariety. -/
structure SamplePath (Z : Subvariety X) (γ : Path (M.point x) (M.point y)) : Prop where
  lands : range γ ⊆ M.value ⁻¹' (Z : Set X)
  maximal : V.dimPointLie y = V.data.g Z
  sheet : M.point x ∈ closure (V.orbitSheet Z x ((V.transportChange γ).act ⁻¹' V.markedGroup y y) ∅)

theorem samplePath_of_parametrizedAlong {γ : Path (M.point x) (M.point y)}
    (hγ : ParametrizedAlong Z γ) (hm : V.dimPointLie y = V.data.g Z) : V.SamplePath Z γ := by
  have hx : x ∈ (Z : Set X) := by simpa using hγ.lands 0
  have hy : ∃ d, Nonempty (M.LocalPlot (Z : Set X) y d) := by simpa using hγ 1
  obtain ⟨_, ⟨A⟩⟩ := hy
  let e := V.transportChange γ
  have h := V.groupGerm_along hγ (e.act ⁻¹' V.markedGroup y y)
  rw [image_preimage_eq _ (Function.RightInverse.surjective e.act_reverse)] at h
  refine ⟨?_, hm, subset_closure ⟨hx, by simp, h.mpr (V.groupGerm_of_max A (V.covers y) hm)⟩⟩
  rintro _ ⟨t, rfl⟩
  exact hγ.lands t

/-- The initial arc stays in the sample marking and enters the
regular open. The rest of the path carries a controlling group
into the group at the prescribed reference point. -/
theorem exists_samplePath (hs : M.Smooth) (hx : x ∈ (Z : Set X)) (hy : y ∈ (Z : Set X))
    (hm : V.dimPointLie y = V.data.g Z) :
    ∃ γ : Path (M.point x) (M.point y), V.SamplePath Z γ := by
  obtain ⟨E, hE, hn, hreg⟩ := M.generic_immersedPlot Z
  obtain ⟨u, hu, hu₀, hh⟩ := M.exists_arc_diff hE hn hx (V.openPatch x x (V.covers x))
  have hl (t) (ht : t ∈ Icc (0 : ℝ) 1) : u t ∈ (Z : Set X) ∩ V.patch x := by
    rcases ht.1.eq_or_lt with rfl | hp
    · rw [hu₀]
      exact ⟨hx, V.covers x⟩
    exact ⟨(hh t ⟨hp, ht.2⟩).2.1, (hh t ⟨hp, ht.2⟩).1⟩
  obtain ⟨hi₁, hy₁, he₁⟩ := hh 1 ⟨zero_lt_one, le_rfl⟩
  obtain ⟨A⟩ := hreg _ hy₁ he₁
  obtain ⟨z, hz, _, hi, hg, _, _, hj⟩ := V.local_control A.toLocalPlot hi₁ (V.openPatch _ _ hi₁)
  have hc := (V.orbitSheet_of_arc hs (V.markedGroup_rational hi) hreg hu hl
    (fun t ht => (hh t ht).2.2) hg).1
  obtain ⟨δ, hδ⟩ := ProjectiveModel.exists_path_of_arc hu hl
  have hjoin : JoinedIn (M.value ⁻¹' ((Z : Set X) ∩ V.patch x)) (M.point (u 0)) (M.point (u 1)) :=
    ⟨δ, fun t => hδ ⟨t, rfl⟩⟩
  rw [hu₀] at hc hjoin
  obtain ⟨γ, hγ⟩ := hjoin.trans hj
  obtain ⟨η, hη, he⟩ := V.groupPath_to_maximal_smooth hs hz hy hm
  have hsub : V.markedGroup x z ⊆ (V.transportChange (γ.trans η)).act ⁻¹' V.markedGroup y y := by
    intro T hT
    change (V.transportChange (γ.trans η)).act T ∈ V.markedGroup y y
    rw [V.transportChange_trans, RationalChange.comp_act,
      V.transportChange_in γ (fun t => (hγ t).2) (V.covers x) hi, RationalChange.comp_act]
    have heq : (V.transition (V.covers x) (V.covers x)).act T = T := by
      simp [RationalChange.act, transition, V.id_change x x (V.covers x)]
    change (V.transportChange η).act ((V.transition (V.covers z) hi).act
      ((V.transition (V.covers x) (V.covers x)).act T)) ∈ V.markedGroup y y
    rw [heq]
    exact he ((V.transition (V.covers z) hi).maps_group (V.compatibility z x z (V.covers z) hi) hT)
  refine ⟨γ.trans η, ?_, hm, closure_mono ?_ hc⟩
  · rw [Path.trans_range]
    refine union_subset ?_ hη
    rintro _ ⟨t, rfl⟩
    exact (hγ t).1
  · exact fun _ h => ⟨h.1, by simp, h.2.2.mono hsub⟩

end ZilberPink.Coordinates.Variation
