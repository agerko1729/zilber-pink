import ZilberPink.GOOpenPaths
import ZilberPink.ReferenceLattice
import ZilberPink.PartialTransport

/-!
# Preserving parallel transport while avoiding a closed set

The possibility of reaching nearby points of an open set
with prescribed transport is locally constant along any path.
This gives equality of transport matrices, without needing a
homotopy of the two paths.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set unitInterval
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {U : Set X} {x y z i j : X} {e : RationalChange r}

private def Reached (U : Set X) (z i x : X) (e : RationalChange r) : Prop :=
  ∃ (h : x ∈ V.patch i) (γ : Path (M.point z) (M.point x)),
    range γ ⊆ M.value ⁻¹' U ∧ V.transition h (V.covers x) * V.transportChange γ = e

private def ReachGerm (U : Set X) (z i x : X) (e : RationalChange r) : Prop :=
  M.Near x fun y => y ∈ U → V.Reached U z i y e

private theorem reach_joined (h : V.Reached U z i x e)
    (hp : JoinedIn (M.value ⁻¹' (V.patch i ∩ U)) (M.point x) (M.point y)) :
    V.Reached U z i y e := by
  obtain ⟨hx, γ, hγ, he⟩ := h
  have hy : y ∈ V.patch i := hp.target_mem.1
  obtain ⟨δ, hδ⟩ := hp
  refine ⟨hy, γ.trans δ, ?_, ?_⟩
  · rw [Path.trans_range]
    exact union_subset hγ (range_subset_iff.mpr fun t => (hδ t).2)
  have hh : V.transportChange δ = V.transition (V.covers y) hy * V.transition hx (V.covers x) :=
    V.transportChange_in δ (fun t => (hδ t).1) hx hy
  rw [V.transportChange_trans_mul, hh, ← mul_assoc, ← mul_assoc, V.transition_mul, V.transition_self,
    one_mul, he]

private theorem reach_change (hi : x ∈ V.patch i) (hj : x ∈ V.patch j)
    (h : V.ReachGerm U z j x e) : V.ReachGerm U z i x (V.transition hi hj * e) := by
  apply (h.and ((V.openPatch i x hi).and (V.locallyConstant i j x hi hj))).mono
  intro y h hy
  obtain ⟨hyj, γ, hγ, he⟩ := h.1 hy
  have hh : V.transition h.2.1 hyj = V.transition hi hj :=
    RationalChange.eq_of_left_eq (congrArg (fun A => A.map (Int.castRingHom ℂ)) h.2.2)
  refine ⟨h.2.1, γ, hγ, ?_⟩
  rw [← V.transition_mul h.2.1 hyj (V.covers y), mul_assoc, he, hh]

private theorem reach_change_iff (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) :
    V.ReachGerm U z j x e ↔ V.ReachGerm U z i x (V.transition hi hj * e) := by
  refine ⟨V.reach_change hi hj, fun h => ?_⟩
  have hh := V.reach_change hj hi h
  rwa [← mul_assoc, V.transition_mul, V.transition_self, one_mul] at hh

variable [IrreducibleSpace X] (hs : M.Smooth) (ho : IsOpen U) (hz : z ∈ U)
include hs ho hz

private theorem near_reach_iff (hi : x ∈ V.patch i) (e : RationalChange r) :
    M.Near x (fun y => V.ReachGerm U z i y e ↔ V.ReachGerm U z i x e) := by
  obtain ⟨W, hw, _, hpath⟩ := M.exists_local_paths_in_open hs ho ⟨z, hz⟩ (V.openPatch i x hi)
  have he {y : X} (hy : M.Near y (· ∈ W)) : V.ReachGerm U z i y e ↔ ∀ t ∈ W ∩ U, V.Reached U z i t e := by
    constructor
    · intro h t ht
      obtain ⟨u, hu, hw, hr⟩ := M.exists_in_open_near ho ⟨z, hz⟩ (hy.and h)
      exact V.reach_joined (hr hu) (hpath u ⟨hw, hu⟩ t ht)
    exact fun h => hy.mono fun t ht hu => h t ⟨ht, hu⟩
  exact hw.near.mono fun _ h => (he h).trans (he hw).symm

private theorem reach_center : V.ReachGerm U z z z 1 := by
  obtain ⟨W, hw, _, hpath⟩ := M.exists_local_paths_in_open hs ho ⟨z, hz⟩ (V.openPatch z z (V.covers z))
  have h : V.Reached U z z z 1 := ⟨V.covers z, .refl _, range_subset_iff.mpr (fun _ => hz), by simp⟩
  exact hw.mono fun t ht hu => V.reach_joined h (hpath z ⟨hw.self, hz⟩ t ⟨ht, hu⟩)

/-- Any transport between points of a nonempty Zariski open
can be realized along a path entirely inside that open. -/
theorem exists_transport_in_open (hx : x ∈ U) (γ : Path (M.point z) (M.point x)) :
    ∃ δ : Path (M.point z) (M.point x), range δ ⊆ M.value ⁻¹' U ∧
      V.transportChange δ = V.transportChange γ := by
  let y := fun t : I => M.value (γ t)
  let P := fun t => V.ReachGerm U z (y t) (y t) (V.transportAlong γ t)
  have hc : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    have hn := V.near_reach_iff hs ho hz (V.covers (y t)) (V.transportAlong γ t)
    have he : ∀ᶠ u in 𝓝 (γ t),
        V.ReachGerm U z (y t) (M.value u) (V.transportAlong γ t) ↔ P t :=
      (M.eventually_point_iff (y t) _).mpr hn
    filter_upwards [V.transportAlong_near γ t, (γ.continuous.tendsto t).eventually he] with s hs he
    obtain ⟨h, ht⟩ := hs
    change V.transition h (V.covers (y s)) * V.transportAlong γ s = V.transportAlong γ t at ht
    have hh := V.reach_change_iff (U := U) (z := z) (e := V.transportAlong γ s) h (V.covers (y s))
    rw [ht] at hh
    exact propext (hh.trans he)
  have h₀ : V.transportAlong γ 0 = 1 := by
    rw [V.transportAlong_zero]
    apply RationalChange.eq_of_left_eq
    simp [RationalChange.ofLattice, LinearMap.toMatrix'_id]
  have ha : P 0 := by
    simpa only [P, y, h₀, Path.source, ProjectiveModel.value_point] using V.reach_center hs ho hz
  have hb : P 1 := (hc.apply_eq_of_preconnectedSpace 0 1) ▸ ha
  simp only [P, y, transportAlong_one, Path.target, ProjectiveModel.value_point] at hb
  obtain ⟨_, δ, hδ, he⟩ := hb.self hx
  exact ⟨δ, hδ, by simpa only [transition_self, one_mul] using he⟩

end ZilberPink.Coordinates.Variation
