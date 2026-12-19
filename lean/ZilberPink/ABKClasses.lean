import ZilberPink.ABKProduct

/-!
# Bounded Hodge classes on a product with constant fiber periods

Every selection invariant under the bounded-class moves projects
to a union of fibers. Its restriction to a compact smooth slice
satisfies Chow's criterion. This gives the bounded-component
property in the project's sense, including arbitrary invariant unions.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter ProjectiveModel
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    {n m r K : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
    {V : Variation M r} {S : Set (V.BoundedClass K)}

private theorem mem_class_image_of_piece_eq (hs : ∀ p q, V.ClassStep K p q → p ∈ S → q ∈ S)
    {x y i : X} (hx : x ∈ V.patch i) (hy : y ∈ V.patch i)
    (he : piece V.label (V.H i x) 0 = piece V.label (V.H i y) 0)
    (h : x ∈ BoundedClass.x '' S) : y ∈ BoundedClass.x '' S := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,hi,hstep⟩ := p.exists_rechart hx
  let t : V.BoundedClass K :=
    ⟨y, i, hy, q.v, q.integral, by rw [← he, ← hi, ← hq]; exact q.hodge, by rw [← hi]; exact q.bound⟩
  exact ⟨t, hs q t (Or.inl ⟨hi,rfl⟩) (hs p q hstep hp), rfl⟩

theorem class_image_iff_of_period_zero_pullback [IrreducibleSpace T]
    (hs : ∀ p q, V.ClassStep K p q → p ∈ S → q ∈ S)
    {f : T → X} (hf : N.RegularInCharts M f) (ht : N.Smooth)
    (hp : (V.pullback hf).data.p (whole T) = 0) (x y : T) :
    f x ∈ BoundedClass.x '' S ↔ f y ∈ BoundedClass.x '' S := by
  let W := V.pullback hf
  let F := fun t : N.Points => f (N.value t) ∈ BoundedClass.x '' S
  have hc : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro u
    let t := N.value u
    apply (N.eventually_point_iff t (fun v => F v = F u)).mpr
    obtain ⟨P⟩ := ht.2.exists_local_plot t
    apply P.near_of_eventually
    have h₀ : P.g 0 ∈ W.patch t := P.center.symm ▸ W.covers t
    have hstep := W.eventually_step_eq_of_period_zero hp P.plot P.lands h₀
    filter_upwards [P.plot.eventually_of_near (W.openPatch t _ h₀),hstep] with s hs' he
    rw [P.center] at he
    have hpiece := (W.polarized t _ hs').piece_eq_of_step_eq (W.polarized t t (W.covers t)) he 0
    apply propext
    exact ⟨mem_class_image_of_piece_eq hs hs' (V.covers (f t)) hpiece,
      mem_class_image_of_piece_eq hs (V.covers (f t)) hs' hpiece.symm⟩
  letI := N.pathConnected_points
  exact Iff.of_eq (hc.apply_eq_of_preconnectedSpace (N.point x) (N.point y))

variable [IrreducibleSpace X] [IrreducibleSpace T] {W : Variation (M.segre N) r}

theorem ConstantFiberPeriods.boundedComponents (h : W.ConstantFiberPeriods) (hw : W.weight = 0)
    (hs : M.Smooth) (ht : N.Smooth) (hk : M.ClassicallyCompact) : W.HasBoundedComponents := by
  apply (W.boundedComponents_iff_closedClassImages hw (M.smooth_segre N hs ht).2).mpr
  intro K S hS
  let t := Classical.arbitrary T
  let A := BoundedClass.x '' S
  let B := (fun x => Product.mk x t) ⁻¹' A
  have he : A = Product.fst ⁻¹' B := by
    ext u
    exact class_image_iff_of_period_zero_pullback hS (M.regular_mk_left N u.fst) ht (h u.fst) u.snd t
  have hb : M.PlotAnalyticSet B := fun hg =>
    W.analytic_class_image hw S hS ((M.regular_mk_right N t).preservesPlots hg)
  change IsClosed A
  rw [he]
  exact (hb.isClosed_of_projective hk.projective hs.2).preimage (M.regular_fst N).continuous

end ZilberPink.Coordinates.Variation
