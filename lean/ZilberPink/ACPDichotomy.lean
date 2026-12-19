import ZilberPink.ACKAssembly

/-!
# Propagation of punctured-neighborhood tests

Suppose a set of line parameters stabilizes off the center
of each small disk, including at infinity. If it misses
one punctured neighborhood then the set is finite.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.LinePatches

open Set Filter
open scoped Topology

private theorem punctured_local {P : ℂ → Prop} {z : ℂ} (h : ∀ᶠ t in 𝓝[≠] z, P t) :
    ∀ᶠ y in 𝓝 z, ∀ᶠ t in 𝓝[≠] y, P t := by
  filter_upwards [eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp h)] with y hy
  by_cases he : y = z
  · rwa [he]
  exact (hy.and (eventually_ne_nhds he)).filter_mono nhdsWithin_le_nhds |>.mono fun _ ht => ht.1 ht.2

private theorem propagate {P : ℂ → Prop} {z : ℂ} (h : ∀ᶠ t in 𝓝[≠] z, P t)
    (he : ∀ y, (∀ᶠ t in 𝓝[≠] y, ¬ P t) ∨ (∀ᶠ t in 𝓝[≠] y, P t)) (y : ℂ) :
    ∀ᶠ t in 𝓝[≠] y, P t := by
  let B := fun y : ℂ => ∀ᶠ t in 𝓝[≠] y, P t
  have hc : IsLocallyConstant B := by
    apply (IsLocallyConstant.iff_eventually_eq B).mpr
    intro u
    rcases he u with hn | hu
    · have hbad (v : ℂ) (hv : ∀ᶠ t in 𝓝[≠] v, ¬ P t) : ¬ B v := by
        intro ht
        obtain ⟨t,ht,hn⟩ := (ht.and hv).exists
        exact hn ht
      exact (punctured_local hn).mono fun v hv => propext (iff_of_false (hbad v hv) (hbad u hn))
    exact (punctured_local hu).mono fun _ hv => propext (iff_of_true hv hu)
  change B y
  rw [hc.apply_eq_of_preconnectedSpace y z]
  exact h

theorem finite_of_stable {S : Set ℂ} (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∉ S)
    (he : ∀ i z, (∀ᶠ t in 𝓝[≠] z, coordinate i t ∈ S) ∨ (∀ᶠ t in 𝓝[≠] z, coordinate i t ∉ S)) :
    S.Finite := by
  classical
  have hf (z : ℂ) : ∀ᶠ t in 𝓝[≠] z, t ∉ S :=
    propagate h (by simpa [coordinate] using he false) z
  have hi : ∀ᶠ t in 𝓝[≠] (1 : ℂ), t⁻¹ ∉ S := by
    have ht : Tendsto (fun t : ℂ => t⁻¹) (𝓝 1) (𝓝 1) := by
      simpa using (continuousAt_id.inv₀ (a := (1 : ℂ)) one_ne_zero).tendsto
    filter_upwards [(ht.eventually (eventually_nhdsWithin_iff.mp (hf 1))).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hn
    apply ht
    simpa using hn
  have hg (i : Bool) (z : ℂ) : ∀ᶠ t in 𝓝[≠] z, coordinate i t ∉ S := by
    cases i
    · exact hf z
    exact propagate hi (by simpa [coordinate] using he true) z
  let X := fun v : Para => coordinate v.1 v.2.val
  let U := fun u : Para => {v | X v ∈ S → X v = X u}
  have hU (u : Para) : U u ∈ 𝓝 u := by
    have hh : ∀ᶠ v in 𝓝 u, v.1 = u.1 := (continuous_fst.tendsto u).eventually (show ∀ᶠ j in 𝓝 u.1, j = u.1 by simp)
    have hq : Continuous (fun v : Para => v.2.val) := continuous_subtype_val.comp continuous_snd
    filter_upwards [hh,(hq.tendsto u).eventually (eventually_nhdsWithin_iff.mp (hg u.1 u.2.val))] with v hv ht h
    unfold X at h ⊢
    rw [hv] at h ⊢
    exact congrArg _ (not_not.mp fun hn => ht hn h)
  obtain ⟨A,_,hA⟩ := isCompact_univ.elim_nhds_subcover U fun t _ => hU t
  apply (A.finite_toSet.image X).subset
  intro z hz
  obtain ⟨v,rfl⟩ := parameter_surjective z
  obtain ⟨u,hu,he⟩ := mem_iUnion₂.mp (hA (mem_univ v))
  exact ⟨u,hu,(he hz).symm⟩

end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.LinePatches
