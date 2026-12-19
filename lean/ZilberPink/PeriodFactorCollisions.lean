import ZilberPink.SmoothPiece
import ZilberPink.EACover

/-!
# Separation of a finite fiber at a generic point

The diagonal is an irreducible component of the fiber
product. A larger component would have larger dimension
and could not have finite fibers over the source.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T}

namespace RegularInCharts

variable (hf : M.RegularInCharts N f) (Y : Subvariety X)

theorem dimension_of_finite_fiberIn (h : ∀ x, ((Y : Set X) ∩ f ⁻¹' {x}).Finite) :
    sdim (hf.imageClosure Y) = sdim Y := by
  letI := M.t1
  obtain ⟨y,hy⟩ := Y.isIrreducible.1
  let A := (Y : Set X) ∩ f ⁻¹' {f y}
  letI : Finite A := (h (f y)).to_subtype
  let Z := ZilberPink.point y
  have hZ : Z ∈ maximalMembers (inside (fiberIn f Y (f y))) := by
    refine ⟨singleton_subset_iff.mpr ⟨hy,rfl⟩,fun C hC hlt => ?_⟩
    obtain ⟨b,hb⟩ := Cover.one_member C.isIrreducible (fun x : A => {x.val})
      (fun _ => isClosed_singleton) (fun x hx => ⟨⟨x,hC hx⟩,rfl⟩)
    have he : y = b.val := hb (hlt.le (show y ∈ (Z : Set X) from rfl))
    exact hlt.not_ge (fun _ hx => (show _ = b.val from hb hx).trans he.symm)
  have hm : IsMin Z := by
    intro C hC
    obtain ⟨t,ht⟩ := C.isIrreducible.nonempty
    exact singleton_subset_iff.mpr ((show t = y from hC ht) ▸ ht)
  have hd : sdim Z = 0 := by rw [sdim,Order.height_eq_zero.mpr hm]; rfl
  have hi := hf.fiber_dim hZ
  exact le_antisymm (hf.sdim_imageClosure_le Y) (by omega)

end RegularInCharts

def fiberCollisions (M : ProjectiveModel X n) (Y : Subvariety X) (f : X → T) : Set (M.Product M) :=
  {u | u.fst ∈ (Y : Set X) ∧ u.snd ∈ (Y : Set X) ∧ f u.fst = f u.snd ∧ u.fst ≠ u.snd}

theorem RegularInCharts.exists_outside_fiberCollisions [IrreducibleSpace X] (hf : M.RegularInCharts N f)
    (Y : Subvariety X) (h : ∀ x, ((Y : Set X) ∩ f ⁻¹' {x}).Finite) :
    ∃ y ∈ (Y : Set X), Product.mk y y ∉ closure (M.fiberCollisions Y f) := by
  let K := M.segre M
  letI := K.noetherian
  let i := M.regular_id.segreMk M.regular_id
  let D := i.imageClosure Y
  let E := (M.productVariety M Y Y : Set (M.Product M)) ∩ {u | f u.fst = f u.snd}
  have hc : IsClosed E := (M.productVariety M Y Y).isClosed.inter
    ((hf.comp (M.regular_fst M)).isClosed_equalizer (hf.comp (M.regular_snd M)))
  have hd : D ∈ inside E := closure_minimal (by rintro _ ⟨y,hy,rfl⟩; exact ⟨⟨hy,hy⟩,rfl⟩) hc
  have hdiag : (D : Set (M.Product M)) ⊆ {u | u.fst = u.snd} :=
    closure_minimal (by rintro _ ⟨y,_,rfl⟩; rfl) M.isClosed_segre_diagonal
  have hd' : sdim D = sdim Y := i.sdim_imageClosure_eq_of_injOn Y (fun _ _ _ _ he => congrArg Product.fst he)
  have hmax : D ∈ maximalMembers (inside E) := by
    refine ⟨hd,fun C hC hDC => ?_⟩
    have hh (y : X) : ((C : Set (M.Product M)) ∩ Product.fst ⁻¹' {y}).Finite := by
      refine ((h (f y)).image (fun t => (Product.mk y t : M.Product M))).subset ?_
      rintro ⟨u,v⟩ ⟨hu,rfl⟩
      exact ⟨v,⟨(hC hu).1.2,(hC hu).2.symm⟩,rfl⟩
    have he := (M.regular_fst M).dimension_of_finite_fiberIn C hh
    have hle : (M.regular_fst M).imageClosure C ≤ Y :=
      closure_minimal (by rintro _ ⟨u,hu,rfl⟩; exact (hC hu).1.1) Y.isClosed
    have hlt := sdim_strictMono (K.height_lt_top _) hDC
    have hu := (sdim_strictMono (M.height_lt_top _)).monotone hle
    omega
  let J := maximalMembers (inside E) \ {D}
  letI : Finite J := ((finite_maximalMembers_inside hc).subset diff_subset).to_subtype
  let F := ⋃ j : J, (j.val : Set (M.Product M))
  have hF : IsClosed F := isClosed_iUnion_of_finite fun j : J => j.val.isClosed
  have hsub : closure (M.fiberCollisions Y f) ⊆ F := by
    refine closure_minimal ?_ hF
    letI := K.t1
    rintro u ⟨hu,hv,he,hn⟩
    obtain ⟨C,hC,hU⟩ := exists_maximal_inside hc (Z := ZilberPink.point u) (singleton_subset_iff.mpr ⟨⟨hu,hv⟩,he⟩)
    have hne : C ≠ D := fun h => hn (hdiag (h ▸ hU rfl))
    exact mem_iUnion.mpr ⟨⟨C,hC,hne⟩,hU rfl⟩
  by_contra! hh
  have hD : (D : Set (M.Product M)) ⊆ F :=
    closure_minimal (by rintro _ ⟨y,hy,rfl⟩; exact hsub (hh y hy)) hF
  obtain ⟨j,hj⟩ := Cover.one_member D.isIrreducible (fun j : J => (j.val : Set (M.Product M)))
    (fun j => j.val.isClosed) (fun _ hx => mem_iUnion.mp (hD hx))
  exact hmax.2 j.val j.property.1.1 (lt_of_le_of_ne hj (Ne.symm j.property.2))

end ZilberPink.Coordinates.ProjectiveModel
