import ZilberPink.GenericImmersion
import ZilberPink.Cover

/-!
# Intrinsic dimension on a closed irreducible subvariety

Restricting the projective coordinates to the subvariety equips it
with a model of its own. Its full-dimensional immersed plots can
then be used even if the original ambient model is reducible.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n) (Y : Subvariety X)

private theorem cone_inter {A B : Set (Vec n)} (ha : AlgebraicCone A) (hb : AlgebraicCone B) :
    AlgebraicCone (A ∩ B) := by
  obtain ⟨S, hS⟩ := ha.1
  obtain ⟨T, hT⟩ := hb.1
  refine ⟨⟨S ∪ T, ?_⟩, fun v hv c hc => ⟨ha.2 _ hv.1 c hc, hb.2 _ hv.2 c hc⟩⟩
  rw [hS, hT]
  ext
  exact ⟨fun h p hp => hp.elim (h.1 p) (h.2 p),
    fun h => ⟨fun p hp => h p (.inl hp), fun p hp => h p (.inr hp)⟩⟩

/-- The same projective embedding, restricted to the points of Y. -/
def onSubvariety : ProjectiveModel (Y : Set X) n where
  rep y := M.rep y.val
  nonzero y := M.nonzero y.val
  injective x y a ha he := Subtype.ext (M.injective _ _ a ha he)
  locallyClosed := by
    obtain ⟨A, B, ha, hb, he⟩ := M.locallyClosed
    obtain ⟨C, hc, hC⟩ := (M.closed_iff _).mp Y.isClosed
    refine ⟨A ∩ C, B, cone_inter ha hc, hb, fun v hv => ?_⟩
    constructor
    · rintro ⟨⟨hA, hvc⟩, hB⟩
      obtain ⟨x, a, ha, rfl⟩ := (he v hv).mp ⟨hA, hB⟩
      have hm := hc.2 _ hvc a⁻¹ (inv_ne_zero ha)
      rw [inv_smul_smul₀ ha] at hm
      exact ⟨⟨x, hC.symm.subset hm⟩, a, ha, rfl⟩
    · rintro ⟨x, a, ha, rfl⟩
      obtain ⟨hA, hB⟩ := (he _ hv).mpr ⟨x.val, a, ha, rfl⟩
      exact ⟨⟨hA, hc.2 _ (hC.subset x.property) a ha⟩, hB⟩
  closed_iff S := by
    constructor
    · intro h
      obtain ⟨C, hC, he⟩ := (M.closed_iff _).mp (Y.isClosed.isClosedMap_subtype_val _ h)
      refine ⟨C, hC, ?_⟩
      change S = Subtype.val ⁻¹' (M.rep ⁻¹' C)
      rw [← he, preimage_image_eq _ Subtype.val_injective]
    · rintro ⟨C, hC, rfl⟩
      exact ((M.closed_iff _).mpr ⟨C, hC, rfl⟩).preimage continuous_subtype_val

include M in
theorem height_whole_subvariety [IrreducibleSpace (Y : Set X)] :
    Order.height (whole (Y : Set X)) = Order.height Y := by
  letI := (M.onSubvariety Y).noetherian
  let f : ↥(Y : Set X) → X := Subtype.val
  let q := Cover.q f continuous_subtype_val Y.isClosed.isClosedMap_subtype_val
  have hm : StrictMono q := by
    intro A B h
    refine lt_of_le_of_ne (image_mono h.le) (fun he => h.ne ?_)
    apply SetLike.coe_injective
    exact Subtype.val_injective.image_injective (congrArg (fun Z : Subvariety X => (Z : Set X)) he)
  have he : q (whole (Y : Set X)) = Y := by
    apply SetLike.coe_injective
    change Subtype.val '' (univ : Set (Y : Set X)) = (Y : Set X)
    simp
  exact (Order.height_eq_of_strictMono q hm
    (Cover.lift_lt f continuous_subtype_val Y.isClosed.isClosedMap_subtype_val) _).trans
    (congrArg Order.height he)

/-- Generic immersed plots without any condition on the ambient base. -/
theorem generic_immersedPlot_on :
    ∃ D : Set X, IsClosed D ∧ ¬ (Y : Set X) ⊆ D ∧
      ∀ x ∈ (Y : Set X), x ∉ D → Nonempty (M.ImmersedPlot Y x (Order.height Y).toNat) := by
  letI := Subtype.irreducibleSpace Y.isIrreducible
  obtain ⟨D, hc, hn, h⟩ := (M.onSubvariety Y).generic_immersedPlot (whole (Y : Set X))
  rw [M.height_whole_subvariety Y] at h
  refine ⟨Subtype.val '' D, Y.isClosed.isClosedMap_subtype_val _ hc, ?_, ?_⟩
  · intro hsub
    apply hn
    intro x _
    exact Subtype.val_injective.mem_set_image.mp (hsub x.property)
  · intro x hx hn
    obtain ⟨A⟩ := h ⟨x, hx⟩ (mem_univ _) (fun hD => hn ⟨_, hD, rfl⟩)
    refine ⟨⟨⟨A.j, Subtype.val ∘ A.g, A.q, A.plot, congrArg Subtype.val A.center,
      .of_forall (fun t => (A.g t).property), A.analytic, A.origin, ?_⟩, A.chart, A.immersed⟩⟩
    obtain ⟨j, hj, U, hU, hr⟩ := A.recovers
    refine ⟨j, hj, U, hU, fun y hy hu hyY => ?_⟩
    obtain ⟨hyj, he⟩ := hr ⟨y, hyY⟩ hy hu (mem_univ _)
    exact ⟨hyj, congrArg Subtype.val he⟩

/-- The affine coordinate differential of any plot germ contained in
the subvariety has rank at most its algebraic dimension. -/
theorem plot_rank_le_sdim {d : ℕ} {g : Vec d → X} {j : Fin n}
    (hg : M.Plot g) (hj : M.rep (g 0) j ≠ 0) (hY : ∀ᶠ t in 𝓝 0, g t ∈ (Y : Set X)) :
    (finrank ℂ (fderiv ℂ (M.chart j ∘ g) 0).toLinearMap.range : ℤ) ≤ sdim Y := by
  classical
  letI := Subtype.irreducibleSpace Y.isIrreducible
  let N := M.onSubvariety Y
  let q : Vec d → (Y : Set X) := fun t =>
    if h : g t ∈ (Y : Set X) then ⟨g t, h⟩ else ⟨g 0, hY.self_of_nhds⟩
  have he : Subtype.val ∘ q =ᶠ[𝓝 0] g := hY.mono fun t ht => by
    simp only [Function.comp_apply, q, dif_pos ht]
  have heq : N.chart j ∘ q =ᶠ[𝓝 0] M.chart j ∘ g := he.mono fun _ h => congrArg (M.chart j) h
  have ha := (hg.analytic_chart hj).congr heq.symm
  have hn : ∀ᶠ t in 𝓝 0, N.rep (q t) j ≠ 0 := by
    filter_upwards [he, hg.eventually_of_near (show M.Near (g 0) (fun x => M.rep x j ≠ 0) from
      ⟨j, hj, univ, univ_mem, fun _ h _ => h⟩)] with t ht ht'
    change M.rep ((Subtype.val ∘ q) t) j ≠ 0
    rwa [ht]
  rw [← heq.fderiv_eq]
  let D := (fderiv ℂ (N.chart j ∘ q) 0).toLinearMap
  obtain ⟨b, hb⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  let e := (finBasis ℂ D.range).equivFun.symm
  let L : Vec (finrank ℂ D.range) →L[ℂ] Vec d := LinearMap.toContinuousLinearMap (b.comp e.toLinearMap)
  have hi : Function.Injective (fderiv ℂ ((N.chart j ∘ q) ∘ L) 0) := by
    rw [fderiv_comp 0 (L.map_zero.symm ▸ ha.differentiableAt) L.differentiableAt, L.fderiv, map_zero]
    intro v w hv
    have h : (D.rangeRestrict.comp b) (e v) = (D.rangeRestrict.comp b) (e w) := Subtype.ext hv
    rw [hb] at h
    exact e.injective h
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [map_zero] using L.continuous.tendsto 0
  let S := whole (Y : Set X)
  have hh := N.immersion_dim_le (N.height_lt_top S) (Z := S) (f := q ∘ L)
    (.of_forall fun _ => mem_univ _) (ht.eventually hn) (ha.comp_of_eq (L.analyticAt 0) L.map_zero) hi
  simpa only [sdim, S, M.height_whole_subvariety Y] using hh

end ZilberPink.Coordinates.ProjectiveModel
