import ZilberPink.AffineBoundaryTest
import ZilberPink.ChartCover

/-!
# Excluding the boundary of a graph over a dense open

Compactify the source to bound the dimensions of the
components at infinity. Compactify the target afterwards
to apply the topological closed graph criterion.
-/

namespace ZilberPink.Coordinates

open Set Topology ProjectiveModel

theorem ProjectiveModel.SameCoordinates.segre_left {X T U : Type}
    [TopologicalSpace X] [TopologicalSpace T] [TopologicalSpace U]
    {n m : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T n} {f : X → T}
    (h : M.SameCoordinates N f) (P : ProjectiveModel U m) :
    (P.segre M).SameCoordinates (P.segre N) (fun t => Product.mk t.fst (f t.snd)) := by
  intro t
  obtain ⟨c,hc,he⟩ := h t.snd
  refine ⟨c,hc,?_⟩
  change Segre.tensor (P.rep t.fst) (N.rep (f t.snd)) = c • Segre.tensor (P.rep t.fst) (M.rep t.snd)
  rw [he]
  simpa only [one_smul,one_mul] using Segre.tensor_smul (P.rep t.fst) (M.rep t.snd) 1 c

namespace ModelObj

variable (A B : ModelObj) {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (Y : Subvariety A.X)

include hf in
theorem exists_graph_boundary_open (hd : sdim Y ≤ sdim (whole B.X)) :
    ∃ U : Set B.X, IsOpen U ∧ U.Nonempty ∧
      ∀ u ∈ closure (A.ambientGraph B f '' (Y : Set A.X)),
        u.snd ∈ U → u ∈ A.ambientGraph B f '' (Y : Set A.X) := by
  let g := A.ambientGraph B f
  let K := A.ambient.product B
  let Z := (A.regular_ambientGraph B hf).imageClosure Y
  let S := g '' (Y : Set A.X)
  let E := closure S \ S
  have hS := Y.isClosed.isLocallyClosed.image (A.isEmbedding_ambientGraph B hf).isInducing
    (A.isLocallyClosed_range_ambientGraph B hf)
  have hc : IsClosed E := isOpen_compl_iff.mp hS.isOpen_coborder
  have hle : E ⊂ (Z : Set K.X) := by
    change E ⊂ closure S
    obtain ⟨y,hy⟩ := Y.isIrreducible.nonempty
    have h : g y ∈ S := mem_image_of_mem _ hy
    exact lt_of_le_of_ne diff_subset fun he => (he.ge (subset_closure h)).2 h
  let π := A.ambient.M.regular_snd B.M
  have hn : closure (Product.snd '' E) ≠ univ := π.closure_ne_univ hc hle
    (((A.regular_ambientGraph B hf).sdim_imageClosure_le Y).trans hd)
  refine ⟨_,isClosed_closure.isOpen_compl,nonempty_compl.mpr hn,fun u hu hv => ?_⟩
  exact by_contra fun hh => hv (subset_closure ⟨u,⟨hu,hh⟩,rfl⟩)

include hf in
theorem covering_of_graph_boundary {C D : ModelObj} {a : C.X → A.X} {b : D.X → B.X} {p : C.X → D.X}
    (ha : C.M.RegularInCharts A.M a) (hb : D.M.RegularInCharts B.M b) (hp : C.M.RegularInCharts D.M p)
    (hi : IsEmbedding ha.onPoints) (hj : Function.Injective b) (he : ∀ t, f (a t) = b (p t))
    (hr : range a = (Y : Set A.X) ∩ f ⁻¹' range b)
    (h : ∀ u ∈ closure (A.ambientGraph B f '' (Y : Set A.X)),
      u.snd ∈ range b → u ∈ A.ambientGraph B f '' (Y : Set A.X))
    (hl : IsLocalHomeomorph hp.onPoints) : IsCoveringMap hp.onPoints := by
  let K := A.ambient.product B.ambient
  have hK : CompactSpace K.M.Points := K.M.compactSpace_points_iff.mpr
    (A.ambient.M.projective_segre B.ambient.M A.ambient_projective B.ambient_projective).classicallyCompact
  let g := A.ambientGraph B f
  let e : (A.ambient.product B).X → K.X := fun u => Product.mk u.fst (B.intoAmbient u.snd)
  have H : (A.ambient.product B).M.SameCoordinates K.M e := B.intoAmbient_coordinates.segre_left A.ambient.M
  let π : C(K.M.Points,B.ambient.M.Points) := (A.ambient.M.regular_snd B.ambient.M).onPoints
  let i := ((H.regular.comp (A.regular_ambientGraph B hf)).comp ha).onPoints
  let j := (B.regular_intoAmbient.comp hb).onPoints
  let S := K.M.value ⁻¹' closure (e '' (g '' (Y : Set A.X)))
  have hi' : IsEmbedding i := by
    apply IsEmbedding.of_comp i.continuous (A.ambient.M.regular_fst B.ambient.M).onPoints.continuous
    exact A.intoAmbient_coordinates.isEmbedding_points.comp hi
  have hj' : Function.Injective j := fun _ _ h => congrArg D.M.point
    (hj (B.intoAmbient_coordinates.isEmbedding.injective (congrArg B.ambient.M.value h)))
  have he' (t : C.M.Points) : π (i t) = j (hp.onPoints t) :=
    congrArg (B.ambient.M.point ∘ B.intoAmbient) (he (C.M.value t))
  have hr' : range i = S ∩ π ⁻¹' range j := by
    ext t
    constructor
    · rintro ⟨u,rfl⟩
      have hu := hr.subset (mem_range_self (C.M.value u))
      have hx : K.M.value (i u) ∈ closure (e '' (g '' (Y : Set A.X))) := subset_closure ⟨_,⟨_,hu.1,rfl⟩,rfl⟩
      exact ⟨hx,_,(he' u).symm⟩
    rintro ⟨ht,v,hv⟩
    let w : (A.ambient.product B).X := ⟨(K.M.value t).fst,b (D.M.value v)⟩
    have hw : e w = K.M.value t := Product.ext rfl (congrArg B.ambient.M.value hv)
    have hs : w ∈ closure (g '' (Y : Set A.X)) := by
      rw [H.isEmbedding.isInducing.closure_eq_preimage_closure_image]
      change e w ∈ closure (e '' (g '' (Y : Set A.X)))
      rwa [hw]
    obtain ⟨z,hz,hw'⟩ := h w hs (mem_range_self (D.M.value v))
    have hz' : f z ∈ range b := ⟨D.M.value v,(congrArg Product.snd hw').symm⟩
    obtain ⟨u,rfl⟩ := hr.symm.subset ⟨hz,hz'⟩
    exact ⟨C.M.point u,congrArg K.M.point ((congrArg e hw').trans hw)⟩
  exact (@covering_of_closed_graph C.M.Points D.M.Points K.M.Points B.ambient.M.Points _ _ _ _ hK _ _
    hp.onPoints i j π hl hi' j.continuous hj' π.continuous he' S
    (isClosed_closure.preimage K.M.continuous_value) hr').1

end ModelObj
end ZilberPink.Coordinates
