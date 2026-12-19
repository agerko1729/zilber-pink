import ZilberPink.FATransport

/-!
# Attainment of signed projection energy

On a compact base a vector with finite monodromy orbit
admits a maximizing transported splitting at each index.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter SplitAnalytic FiniteMonodromy FixedPart
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {z : X} {v : Vec r}

theorem exists_max_projection (hs : M.Smooth) (hk : M.ClassicallyCompact)
    (hv : V.FiniteMonodromyOrbit z v) (p : ℤ) :
    ∃ (x : X) (γ : Path (M.point x) (M.point z)), ∀ (y : X) (η : Path (M.point y) (M.point z)),
      energy V.weight p (V.Q z) (V.transportedProjection η v p) ≤
      energy V.weight p (V.Q z) (V.transportedProjection γ v p) := by
  classical
  letI := M.pathConnected_points
  let E := fun (x : X) (γ : Path (M.point x) (M.point z)) =>
    energy V.weight p (V.Q z) (V.transportedProjection γ v p)
  change ∃ x γ, ∀ y η, E y η ≤ E x γ
  by_contra hn
  push Not at hn
  have hlocal (x : X) : ∃ y η, M.Near x (fun t => ∀ δ, E t δ < E y η) := by
    let K := (V.finite_transported_vectors hv x).toFinset
    have hK (γ : Path (M.point x) (M.point z)) : (V.transportChange γ).v.mulVec v ∈ K :=
      (Set.Finite.mem_toFinset _).mpr ⟨γ, rfl⟩
    let g := fun (t : X) (u : Vec r) => energy V.weight p (V.Q x) ((projector V.label (V.H x t) p).mulVec u)
    obtain ⟨u, hu, hmax⟩ := K.exists_max_image (g x) ⟨_, hK (PathConnectedSpace.somePath _ _)⟩
    obtain ⟨γ, rfl⟩ := (Set.Finite.mem_toFinset _).mp hu
    obtain ⟨y, η, hgt⟩ := hn x γ
    have hlt : ∀ᶠ t in 𝓝 (M.point x), ∀ u ∈ K, g (M.value t) u < E y η := by
      apply (eventually_all_finset K).mpr
      intro u hu
      have hc : ContinuousAt (fun t => g (M.value t) u) (M.point x) :=
        continuous_energy.continuousAt.comp (V.continuousAt_marked_projection hs x u p)
      apply hc.eventually_lt continuousAt_const
      exact ((hmax u hu).trans_eq (V.transported_energy_eq γ v p).symm).trans_lt hgt
    have hh := (M.eventually_point_iff x _).mp hlt
    refine ⟨y, η, ((V.open_connectedPatch hs x x (V.mem_connectedPatch x)).and hh).mono ?_⟩
    intro t ht δ
    obtain ⟨ξ, he⟩ := V.projection_from_center ht.1 δ
    change energy V.weight p (V.Q z) (V.transportedProjection δ v p) < E y η
    rw [he, V.marked_projection_energy]
    exact ht.2 _ (hK ξ)
  choose y η hy using hlocal
  obtain ⟨F, hF⟩ := hk (fun x => {t | ∀ δ, E t δ < E (y x) (η x)}) hy
  obtain ⟨i, hi, _⟩ := hF z
  obtain ⟨i, _, hmax⟩ := F.exists_max_image (fun x => E (y x) (η x)) ⟨i, hi⟩
  obtain ⟨j, hj, hlt⟩ := hF (y i)
  exact (hlt (η i)).not_ge (hmax j hj)

end ZilberPink.Coordinates.Variation
