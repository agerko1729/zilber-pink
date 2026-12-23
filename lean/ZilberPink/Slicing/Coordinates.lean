import ZilberPink.AffineBoundaryTest
import ZilberPink.AffinePrincipalDimension
import ZilberPink.BBTIndexTarget
import ZilberPink.PeriodRationalGeneric
import ZilberPink.PeriodRationalImageOpen
import ZilberPink.ZLBase

/-!
# A common coordinate slice

Each subvariety projects dominantly onto the same affine space.
A proper closed subset has lower dimension, so its image has proper
closure. Avoid these closures and the complement of a dense open
in each projection image, simultaneously for a countable family.
-/

namespace ZilberPink.Coordinates.Slicing

open Set Function Filter
open scoped Topology
noncomputable section
variable {B : ModelObj} {m : ℕ} (j : Fin B.n) (q : Fin m → Fin B.n)

private abbrev target (m : ℕ) := AffinePrincipal.obj (PeriodAffine.unit m) one_ne_zero

private theorem exclusions (Z : Subvariety B.X) (hd : sdim Z = m)
    (hg : (B.M.coordinateTest Z j q ∩ (Z : Set B.X)).Nonempty)
    {D : Set (Set B.X)} (hn : D.Countable) (hb : ∀ T ∈ D, IsClosed T ∧ ¬ (Z : Set B.X) ⊆ T) :
    ∃ S : Set (Set (target m).X), S.Countable ∧ (∀ T ∈ S, IsClosed T ∧ T ≠ univ) ∧
      ∀ y ∉ ⋃₀ S, ∃ x ∈ (Z : Set B.X), x ∈ B.M.coordinateTest Z j q ∧
        PeriodAffine.into (B.M.chart j x ∘ q) = y ∧ x ∉ ⋃₀ D := by
  let U := B.M.coordinateTest Z j q
  have ho : IsOpen U := B.M.isOpen_coordinateTest _ _ _
  let X := ↥(U ∩ (Z : Set B.X))
  letI := Subtype.irreducibleSpace (SmoothPiece.irreducible_open ho hg)
  let M := B.M.onOpenClosed ho Z.isClosed
  let N := (target m).M
  have hdim : (Order.height Z).toNat = m := by unfold sdim at hd; omega
  have hm : M.SmoothOfDim (Order.height Z).toNat := B.M.smooth_on_goodCoordinates ho (by
    rw [hdim]
    exact fun _ h => ⟨j, q, h.1⟩)
  have he : sdim (whole X) ≤ sdim (whole (target m).X) := by
    rw [AffinePrincipal.dimension]
    exact (congrArg Int.ofNat hm.eq_height).symm.le.trans hd.le
  let f : X → (target m).X := fun x => PeriodAffine.into (B.M.chart j x.val ∘ q)
  have hf : M.RegularInCharts N f := by
    intro x
    refine ⟨univ, j, (0 : Fin (m + 1)), Fin.cons 1 (fun i => MvPolynomial.X (q i)), fun _ => 1,
      isOpen_univ, mem_univ _, fun y _ => ⟨y.property.1.1, AffinePrincipal.nonzero _ _, ?_⟩⟩
    rw [show N.chart (0 : Fin (m + 1)) (f y) = Fin.cons 1 (M.chart j y ∘ q) from PeriodAffine.chart_into _]
    intro i
    induction i using Fin.cases <;> simp
  have him : hf.imageClosure (whole X) = whole (target m).X := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨_, s, _, ht, _⟩ := B.M.section_of_coordinateTest ho x hdim x.property.1
    have hc : Tendsto PeriodAffine.coords (𝓝 (N.point (f x))) (𝓝 (M.chart j x ∘ q)) := by
      have eq : PeriodAffine.coords (N.point (f x)) = M.chart j x ∘ q := PeriodAffine.coords_into _
      rw [← eq]
      exact PeriodAffine.coords.continuous.tendsto _
    suffices h : ∀ᶠ t in 𝓝 (N.point (f x)), N.value t ∈ (hf.imageClosure (whole X) : Set _) by
      exact le_antisymm (le_whole _) (N.subset_closed_of_near (hf.imageClosure (whole X)).isClosed
        (mem_univ (f x)) (((N.eventually_point_iff _ _).mp h).mono fun _ hy _ => hy))
    filter_upwards [hc.eventually ht] with t h
    obtain ⟨hq, y, _, hy⟩ := h
    have hv : f y = PeriodAffine.into (PeriodAffine.coords t) :=
      congrArg PeriodAffine.into ((congrArg (· ∘ q) hy).trans hq)
    exact subset_closure ⟨y, mem_univ _, hv.trans (congrArg N.value (PeriodAffine.coords.symm_apply_apply t))⟩
  obtain ⟨O, hO, ⟨y, _, hy⟩, hsub⟩ := hf.exists_open_in_image (whole X)
  rw [him] at hsub
  let K := fun T : Set B.X => closure (f '' (Subtype.val ⁻¹' T))
  refine ⟨insert Oᶜ (K '' D), (hn.image K).insert _, ?_, ?_⟩
  · rintro _ (rfl | ⟨T, hT, rfl⟩)
    · exact ⟨hO.isClosed_compl, fun h => (h.ge (mem_univ y)) hy⟩
    obtain ⟨hc, hne⟩ := hb T hT
    obtain ⟨x, hx, hu, ht⟩ := Z.isIrreducible.2 _ _ ho hc.isOpen_compl
      (inter_comm _ _ ▸ hg) (not_subset.mp hne)
    have hi : (Subtype.val ⁻¹' T : Set X) ⊂ univ :=
      lt_of_le_of_ne (subset_univ _) (fun h => ht (h.ge (mem_univ (⟨x, hu, hx⟩ : X))))
    exact ⟨isClosed_closure, hf.closure_ne_univ (hc.preimage continuous_subtype_val) hi he⟩
  intro t ht
  have hO' : t ∈ O := by_contra fun h => ht ⟨Oᶜ, mem_insert _ _, h⟩
  obtain ⟨x, _, rfl⟩ := hsub ⟨mem_univ _, hO'⟩
  refine ⟨x.val, x.property.2, x.property.1, rfl, ?_⟩
  rintro ⟨T, hT, hx⟩
  exact ht ⟨K T, mem_insert_of_mem _ (mem_image_of_mem _ hT), subset_closure ⟨x, hx, rfl⟩⟩

/-- One slice meets every member at a point avoiding all of its
prescribed proper closed subsets. -/
theorem common_coordinates {E : Set (Subvariety B.X)}
    (hc : E.Countable) (hd : ∀ Z ∈ E, sdim Z = m)
    (hg : ∀ Z ∈ E, (B.M.coordinateTest Z j q ∩ (Z : Set B.X)).Nonempty)
    (D : Subvariety B.X → Set (Set B.X)) (hn : ∀ Z ∈ E, (D Z).Countable)
    (hb : ∀ Z ∈ E, ∀ T ∈ D Z, IsClosed T ∧ ¬ (Z : Set B.X) ⊆ T) :
    ∃ a : Vec m, ∀ Z ∈ E, ∃ x ∈ (Z : Set B.X),
      x ∈ B.M.coordinateTest Z j q ∧ B.M.chart j x ∘ q = a ∧ x ∉ ⋃₀ D Z := by
  letI := hc.to_subtype
  let N := (target m).M
  letI := N.locallyCompactSpace_points
  choose S hs ht hu using fun Z : E =>
    exclusions j q Z.val (hd _ Z.property) (hg _ Z.property) (hn _ Z.property) (hb _ Z.property)
  obtain ⟨y, _, hy⟩ := N.exists_avoiding_countable (whole (target m).X) (countable_iUnion hs) (by
    intro T hT
    obtain ⟨Z, hZ⟩ := mem_iUnion.mp hT
    exact ⟨(ht Z T hZ).1, fun h => (ht Z T hZ).2 (univ_subset_iff.mp h)⟩)
  refine ⟨PeriodAffine.coords (N.point y), fun Z hZ => ?_⟩
  obtain ⟨x, hx, hg, he, hn⟩ := hu ⟨Z, hZ⟩ y fun ⟨T, hT, h⟩ => hy ⟨T, mem_iUnion.mpr ⟨_, hT⟩, h⟩
  exact ⟨x, hx, hg, he ▸ (PeriodAffine.coords_into _).symm, hn⟩

end
end ZilberPink.Coordinates.Slicing
