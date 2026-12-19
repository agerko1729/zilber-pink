import ZilberPink.ZTBasis

/-!
# Lifted coordinate neighborhoods
-/

namespace ZilberPink.Coordinates.TraceBound

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {Y : Type*} [TopologicalSpace Y] {π : Y → M.Points}

theorem lift_parameter (hs : M.SmoothOfDim d) (hπ : IsLocalHomeomorph π) (y : Y) :
    ∃ A : Parameter y d, M.Plot (M.value ∘ π ∘ A.g) := by
  obtain ⟨e, he, rfl⟩ := hπ y
  obtain ⟨B, hb⟩ := base_parameter hs (e y)
  let g := e.symm ∘ B.g
  let q := B.q ∘ e
  have ht := B.to_center.eventually (e.open_target.mem_nhds (e.map_source he))
  have hg : ∀ᶠ t in 𝓝 0, ContinuousAt g t ∧ q (g t) = t := by
    filter_upwards [B.gc, ht] with t h h'
    refine ⟨(e.symm.continuousAt h').comp h.1, ?_⟩
    change B.q (e (e.symm (B.g t))) = _
    rw [e.right_inv h', h.2]
  have hq : ∀ᶠ z in 𝓝 y, ContinuousAt q z ∧ g (q z) = z := by
    filter_upwards [e.open_source.mem_nhds he, (e.continuousAt he).eventually B.qc] with z hz h
    refine ⟨h.1.comp (e.continuousAt hz), ?_⟩
    change e.symm (B.g (B.q (e z))) = _
    rw [h.2, e.left_inv hz]
  have hy : g 0 = y := by simp only [g, Function.comp_apply, B.start, e.left_inv he]
  have h : M.value ∘ B.g =ᶠ[𝓝 0] M.value ∘ e ∘ g :=
    ht.mono fun t h' => congrArg M.value (e.right_inv h').symm
  obtain ⟨j,hj,ha⟩ := hb
  refine ⟨⟨g, q, hy, hg, hq⟩, j, ?_, ha.congr (h.fun_comp _)⟩
  exact (hj.and h).mono fun _ hh => hh.2 ▸ hh.1

theorem parameter_cover (hs : M.SmoothOfDim d) (e : Y ≃ₜ M.Points) (w : Y) :
    IsLocalHomeomorph (e ∘ PathCover.Total.proj (z := w)) := by
  have hb : PathCover.HasBasis Y := by
    intro U ho x hx
    obtain ⟨A, _⟩ := lift_parameter hs e.isLocalHomeomorph x
    exact A.simple (ho.mem_nhds hx)
  exact e.isLocalHomeomorph.comp (PathCover.isCoveringMap hb w).isLocalHomeomorph

end ZilberPink.Coordinates.TraceBound
