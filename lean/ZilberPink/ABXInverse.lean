import ZilberPink.ABXCuts
import ZilberPink.ComponentAction

/-!
# Dimension of an inverse image over the regular part of the image closure

Intersect the graph equations with a product of two possibly singular
subvarieties. Over a regular target chart its parameters suffice to
express the graph equations. Local coordinates on a component of
the inverse image then isolate a point of the product.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.RegularInCharts

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T} (hf : M.RegularInCharts N f)
    {Y W : Subvariety X} {B : Subvariety T}

theorem inverse_dim_of_regular (hB : B ≤ hf.imageClosure Y)
    (hW : W ∈ maximalMembers (inside ((Y : Set X) ∩ f ⁻¹' (B : Set T))))
    {D : Set T} (hD : IsClosed D) (hn : ¬ (W : Set X) ⊆ f ⁻¹' D)
    (hreg : ∀ t ∈ (hf.imageClosure Y : Set T), t ∉ D →
      Nonempty (N.ImmersedPlot (hf.imageClosure Y) t (Order.height (hf.imageClosure Y)).toNat)) :
    sdim Y + sdim B - sdim (hf.imageClosure Y) ≤ sdim W := by
  letI := M.noetherian
  have hc := Y.isClosed.inter (B.isClosed.preimage hf.continuous)
  obtain ⟨A,hA,hnA,he⟩ := exists_component_isolation hc hW
  obtain ⟨H,hH,hnH,hr⟩ := M.generic_immersedPlot_on W
  have hAH := W.isIrreducible.2 _ _ hA.isOpen_compl hH.isOpen_compl (not_subset.mp hnA) (not_subset.mp hnH)
  obtain ⟨x,hx,⟨hxA,hxH⟩,hxD⟩ := W.isIrreducible.2 _ _ (hA.isOpen_compl.inter hH.isOpen_compl)
    (hD.preimage hf.continuous).isOpen_compl hAH (not_subset.mp hn)
  obtain ⟨hxY,hxB⟩ := hW.1 hx
  obtain ⟨L⟩ := hreg (f x) (hB hxB) hxD
  obtain ⟨C⟩ := hr x hx hxH
  let R := M.segre N
  let S := M.productVariety N Y B
  let a : M.Product N := ⟨x, f x⟩
  let P := L.q ∘ N.chart L.j
  let F := fun y : M.Product N => P (f y.fst) - P y.snd
  let Q := fun y : M.Product N => C.q (M.chart C.j y.fst)
  have ha : a ∈ (S : Set (M.Product N)) := ⟨hxY,hxB⟩
  have hP : N.GermAnalytic P (f x) := L.toLocalPlot.germAnalytic_parameters
  have hleft : R.GermAnalytic (fun y => P (f y.fst)) a :=
    (hf.comp (M.regular_fst N)).pull_germAnalytic (x := a) hP
  have hright : R.GermAnalytic (fun y => P y.snd) a := (M.regular_snd N).pull_germAnalytic (x := a) hP
  have hF : R.GermAnalytic F a := hleft.sub_vec hright
  have hQ : R.GermAnalytic Q a :=
    (M.regular_fst N).pull_germAnalytic (x := a) C.toLocalPlot.germAnalytic_parameters
  have hn := (hf.comp (M.regular_fst N)).preimage_near (y := a) L.recovers
  have hn' := (M.regular_snd N).preimage_near (y := a) L.recovers
  have hn'' := (M.regular_fst N).preimage_near (y := a) ((M.near_of_isOpen hA.isOpen_compl hxA).and C.recovers)
  have hi : R.Near a (fun y => y ∈ (S : Set (M.Product N)) → F y = F a → Q y = Q a → y = a) := by
    refine (hn.and (hn'.and hn'')).mono ?_
    intro y hy hyS hyF hyQ
    have hfy : f y.fst ∈ (hf.imageClosure Y : Set T) := subset_closure ⟨y.fst,hyS.1,rfl⟩
    have hPe : P (f y.fst) = P y.snd := sub_eq_zero.mp (hyF.trans (sub_self _))
    have hyf : f y.fst = y.snd :=
      (hy.1 hfy).2.symm.trans ((congrArg L.g hPe).trans (hy.2.1 (hB hyS.2)).2)
    have hyW : y.fst ∈ (W : Set X) := (he ⟨hyS.1,show f y.fst ∈ (B : Set T) from hyf.symm ▸ hyS.2⟩).resolve_right hy.2.2.1
    have he' : y.fst = x := (hy.2.2.2 hyW).2.symm.trans ((congrArg C.g (hyQ.trans C.origin)).trans C.center)
    exact Product.ext he' (hyf.symm.trans (congrArg f he'))
  have hd := (M.add_sdim_le_product N Y B).trans (sdim_le_of_isolated_cut ha hF hQ hi)
  change sdim Y + sdim B ≤ sdim (hf.imageClosure Y) + sdim W at hd
  omega

/-- One proper Zariski closed exceptional set in the source works
simultaneously for every intermediate target subvariety. -/
theorem exists_large_inverse_image (Y : Subvariety X) :
    ∃ E : Set X, IsClosed E ∧ E ⊂ (Y : Set X) ∧
      ∀ (Z : Subvariety X) (B : Subvariety T), Z ≤ Y → ¬ (Z : Set X) ⊆ E →
        hf.imageClosure Z ≤ B → B ≤ hf.imageClosure Y →
        ∃ W : Subvariety X, Z ≤ W ∧ W ≤ Y ∧ hf.imageClosure W ≤ B ∧
          sdim Y + sdim B - sdim (hf.imageClosure Y) ≤ sdim W := by
  letI := M.noetherian
  obtain ⟨D,hD,hn,hr⟩ := N.generic_immersedPlot_on (hf.imageClosure Y)
  let E := (Y : Set X) ∩ f ⁻¹' D
  have hE : E ⊂ (Y : Set X) := by
    refine lt_of_le_of_ne inter_subset_left fun he => hn (closure_minimal ?_ hD)
    rintro _ ⟨x,hx,rfl⟩
    exact (he.ge hx).2
  refine ⟨E, Y.isClosed.inter (hD.preimage hf.continuous), hE, fun Z B hZY hZE hZB hBY => ?_⟩
  have hZ : Z ∈ inside ((Y : Set X) ∩ f ⁻¹' (B : Set T)) :=
    fun x hx => ⟨hZY hx,hZB (subset_closure ⟨x,hx,rfl⟩)⟩
  obtain ⟨W,hW,hle⟩ := exists_maximal_inside (Y.isClosed.inter (B.isClosed.preimage hf.continuous)) hZ
  have hn' : ¬ (W : Set X) ⊆ f ⁻¹' D := fun hh => hZE (fun _ hx => ⟨hZY hx,hh (hle hx)⟩)
  refine ⟨W,hle,fun _ hx => (hW.1 hx).1,closure_minimal ?_ B.isClosed,hf.inverse_dim_of_regular hBY hW hD hn' hr⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (hW.1 hx).2

end ZilberPink.Coordinates.ProjectiveModel.RegularInCharts
