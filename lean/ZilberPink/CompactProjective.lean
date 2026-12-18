import ZilberPink.ComplexTopology
import ZilberPink.AnalyticConeChow

/-!
# The cone over a classically compact set

A line through a nonzero vector that misses a compact set of projective
points still misses it after a sufficiently small perturbation.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set ComplexGerms
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {A : Set X}

private theorem scaled_chart {j : Fin n} {x : X} (hj : M.rep x j ≠ 0) (a : ℂ) :
    a • M.rep x = (a * M.rep x j) • M.chart j x := by
  funext i
  change a * M.rep x i = (a * M.rep x j) * (M.rep x i / M.rep x j)
  rw [mul_assoc, mul_div_cancel₀ _ hj]

theorem isClosed_coneOf_of_compact (hA : IsCompact (M.value ⁻¹' A)) : IsClosed (M.coneOf A) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  have hv₀ : v ≠ 0 := fun h => hv (Or.inl h)
  have ht : ∀ᶠ w in 𝓝 v, ∀ y ∈ M.value ⁻¹' A, ∀ a : ℂ, w ≠ a • M.rep (M.value y) := by
    apply hA.eventually_forall_of_forall_eventually
    intro y hy
    obtain ⟨j, hj⟩ : ∃ j, M.rep (M.value y) j ≠ 0 := by
      by_contra! h
      exact M.nonzero _ (funext h)
    have hn : v ≠ v j • M.chart j (M.value y) := by
      intro h
      have hvj : v j ≠ 0 := fun he => hv₀ (by simpa [he] using h)
      apply hv
      right
      refine ⟨M.value y, hy, v j / M.rep (M.value y) j, div_ne_zero hvj hj, ?_⟩
      rwa [scaled_chart hj, div_mul_cancel₀ _ hj]
    let f := fun p : Vec n × M.Points => p.1 - p.1 j • M.chart j (M.value p.2)
    have hf : ContinuousAt f (v, y) := continuousAt_fst.sub
      (((continuous_apply j).comp continuous_fst).continuousAt.smul
        ((M.continuousAt_chart hj).comp_of_eq continuousAt_snd rfl))
    have hj' := (continuous_snd.tendsto (v, y)).eventually ((M.isOpen_points_chart j).mem_nhds hj)
    filter_upwards [hf.eventually_ne (sub_ne_zero.mpr hn), hj'] with u hu hju a he
    apply hu
    change u.1 - u.1 j • M.chart j (M.value u.2) = 0
    rw [he, sub_eq_zero]
    exact scaled_chart hju a
  filter_upwards [ht, eventually_ne_nhds hv₀] with w hw hn h
  obtain ⟨x, hx, a, _, he⟩ := h.resolve_left hn
  exact hw (M.point x) hx a he

theorem ClassicallyCompact.isClosed_repCone (hM : M.ClassicallyCompact) :
    IsClosed M.repCone := by
  haveI := M.compactSpace_points_iff.mpr hM
  have he : M.coneOf univ = M.repCone := by ext; simp [coneOf, repCone]
  rw [← he]
  exact isClosed_coneOf_of_compact isCompact_univ

/-- Away from the vertex the cone is locally closed algebraic.
If it is classically closed, it is therefore an analytic cone. -/
theorem analyticCone_of_isClosed_repCone (hM : IsClosed M.repCone) :
    AnalyticCone M.repCone := by
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · rintro u (rfl | ⟨x, b, hb, rfl⟩) a
    · exact Or.inl (smul_zero a)
    by_cases ha : a = 0
    · exact Or.inl (by rw [ha, zero_smul])
    exact Or.inr ⟨x, a * b, mul_ne_zero ha hb, smul_smul _ _ _⟩
  intro v hv
  by_cases hm : v ∈ M.repCone
  swap
  · apply ZerosAt.empty.congr
    filter_upwards [hM.isOpen_compl.mem_nhds hm] with y hy
    exact iff_of_false (fun h => h) hy
  obtain ⟨C, D, hC, hD, he⟩ := M.locallyClosed
  have hk : v ∉ D := ((he v hv).mpr (hm.resolve_left hv)).2
  apply (hC.zerosAt v).congr
  filter_upwards [eventually_ne_nhds hv, hD.isClosed.isOpen_compl.mem_nhds hk] with y hy hn
  exact ⟨fun h => Or.inr ((he y hy).mp ⟨h, hn⟩), fun h => ((he y hy).mpr (h.resolve_left hy)).1⟩

/-- Classical compactness makes the cone classically closed.
Chow's theorem then makes it a polynomial zero locus. -/
theorem ClassicallyCompact.projective (hM : M.ClassicallyCompact) : M.Projective :=
  (analyticCone_of_isClosed_repCone hM.isClosed_repCone).algebraic

/-- A quasi-projective model has projective image exactly when
its complex points form a compact space. -/
theorem classicallyCompact_iff_projective (M : ProjectiveModel X n) :
    M.ClassicallyCompact ↔ M.Projective :=
  ⟨ClassicallyCompact.projective, Projective.classicallyCompact⟩

end ZilberPink.Coordinates.ProjectiveModel
