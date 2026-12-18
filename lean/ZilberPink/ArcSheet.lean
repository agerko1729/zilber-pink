import ZilberPink.OrbitSheet
import Mathlib.Topology.Path

/-!
# A marked sheet at the endpoint of a continuous arc

On the regular part of the arc a group bound on relative germs
is locally constant. At the remaining endpoint only pointwise
containment and the orbit dimension of the fixed group are needed.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} {u : ℝ → X}

theorem ProjectiveModel.exists_path_of_arc {S : Set X}
    (hu : ContinuousOn (M.point ∘ u) (Icc 0 1)) (hy : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ S) :
    ∃ γ : Path (M.point (u 0)) (M.point (u 1)), range γ ⊆ M.value ⁻¹' S := by
  let γ : Path (M.point (u 0)) (M.point (u 1)) := ⟨⟨_, hu.restrict⟩, rfl, rfl⟩
  exact ⟨γ, by rintro _ ⟨t, rfl⟩; exact hy t t.property⟩

namespace Variation

variable (V : Variation M r) {Y : Subvariety X} {E : Set X} {i x : X} {G : Set (Mat r)}

/-- A group bound at one end of the regular part propagates
throughout that part in the common marking. -/
theorem mem_orbitSheet_on_arc
    (hreg : ∀ y ∈ (Y : Set X), y ∉ E → Nonempty (M.ImmersedPlot Y y (Order.height Y).toNat))
    (hu : ContinuousOn (M.point ∘ u) (Ioc 0 1))
    (hy : ∀ t ∈ Ioc (0 : ℝ) 1, u t ∈ (Y : Set X) ∩ V.patch i)
    (he : ∀ t ∈ Ioc (0 : ℝ) 1, u t ∉ E) (hg : V.GroupGerm Y i G (u 1)) :
    MapsTo (M.point ∘ u) (Ioc 0 1) (V.orbitSheet Y i G E) := by
  let T := Ioc (0 : ℝ) 1
  let P := fun t : T => V.GroupGerm Y i G (u t)
  have : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Ioc
  have hl : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).mpr fun t => ?_
    obtain ⟨A⟩ := hreg _ (hy t t.property).1 (he t t.property)
    have hn := V.near_groupGerm_iff A.toLocalPlot (hy t t.property).2 G
    have hh : ∀ᶠ z in 𝓝 (M.point (u t)), M.value z ∈ (Y : Set X) →
        (V.GroupGerm Y i G (M.value z) ↔ P t) := (M.eventually_point_iff _ _).mpr hn
    filter_upwards [(hu.restrict.tendsto t).eventually hh] with v hv
    exact propext (hv (hy v v.property).1)
  intro t ht
  have heq := hl.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨1, zero_lt_one, le_rfl⟩
  exact ⟨(hy t ht).1, he t ht, heq.mpr hg⟩

variable [IrreducibleSpace X]

/-- The torus operators in a flat marking are continuous on complex
points even when the splitting frames themselves are discontinuous. -/
theorem continuousAt_torusOperator (hs : M.Smooth) (hi : x ∈ V.patch i) (z : ℂ) (k l : Fin r) :
    ContinuousAt (fun w => torusOperator V.weight V.label (V.H i (M.value w)) z k l) (M.point x) := by
  obtain ⟨A⟩ := hs.2.exists_local_plot x
  let F := fun y => torusOperator V.weight V.label (V.H i y) z k l
  have ht : ContinuousAt (F ∘ A.g) 0 :=
    (V.torusOperator_analyticAt A.plot (A.center.symm ▸ hi) z k l).continuousAt
  intro W hW
  have h : ∀ᶠ t in 𝓝 0, F (A.g t) ∈ W :=
    ht.eventually (show W ∈ 𝓝 (F (A.g 0)) by rwa [A.center])
  exact (M.eventually_point_iff x (fun w => F (M.value w) ∈ W)).mpr (A.near_of_eventually h)

/-- The arc may start at a singular point. Its group lies in the fixed
group, whose orbit rank is the same at both endpoints. -/
theorem orbitSheet_of_arc (hs : M.Smooth) (hG : RationalGroup G)
    (hreg : ∀ y ∈ (Y : Set X), y ∉ E → Nonempty (M.ImmersedPlot Y y (Order.height Y).toNat))
    (hu : ContinuousOn (M.point ∘ u) (Icc 0 1))
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ (Y : Set X) ∩ V.patch i)
    (he : ∀ t ∈ Ioc (0 : ℝ) 1, u t ∉ E) (hg : V.GroupGerm Y i G (u 1)) :
    M.point (u 0) ∈ closure (V.orbitSheet Y i G E) ∧ V.markedGroup i (u 0) ⊆ G ∧
      Filtered.rank (parabolicSpace V.label (V.H i (u 0))) (lieSpace hG) =
        Filtered.rank (parabolicSpace V.label (V.H i (u 1))) (lieSpace hG) := by
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hplot := V.mem_orbitSheet_on_arc hreg (hu.mono Ioc_subset_Icc_self)
    (fun t ht => hy t (Ioc_subset_Icc_self ht)) he hg
  have hcl : M.point (u 0) ∈ closure (V.orbitSheet Y i G E) :=
    ((hu 0 h₀).mono Ioc_subset_Icc_self).mem_closure (by rwa [closure_Ioc zero_ne_one]) hplot
  have hsub := V.markedGroup_subset_of_mem_closure_orbitSheet hs hG (hy 0 h₀).2 hcl
  have hT : ∀ t ∈ Icc (0 : ℝ) 1, hodgeTorus V.weight V.label (V.H i (u t)) ⊆ G := by
    intro t ht
    refine (torus_le_pointGroup _ _ _).trans ?_
    rcases ht.1.eq_or_lt with rfl | hp
    · exact hsub
    · exact ((hplot ⟨hp, ht.2⟩).2.2.self (hy t ht).1).2
  have hc : ContinuousTorus V.weight V.label (V.H i ∘ u) (Icc 0 1) := by
    intro z _ k l t ht
    exact (V.continuousAt_torusOperator hs (hy t ht).2 z k l).tendsto.comp (hu t ht)
  exact ⟨hcl, hsub, orbit_constant isPreconnected_Icc hc
    (fun t ht => (V.polarized _ _ (hy t ht).2).basis) hG hT h₀ h₁⟩

end Variation
end ZilberPink.Coordinates
