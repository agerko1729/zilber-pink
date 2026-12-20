import ZilberPink.PeriodFactorCollisions
import ZilberPink.MTPullback

/-!
# Transferring optimality along a closed correspondence

Only the part lying over the input must cover it with finite fibers.
It suffices for the two pointwise orbit ranks to agree there.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.RegularInCharts

open Set TopologicalSpace

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : T → X}
    (hf : N.RegularInCharts M f) {A : Set X} {B : Set T}

theorem imageClosure_inside (ha : IsClosed A) (hb : IsClosed B) (he : f '' B = A) :
    hf.imageClosure '' inside B = inside A := by
  letI := N.noetherian
  ext Y
  constructor
  · rintro ⟨Z,hZ,rfl⟩
    exact closure_minimal ((image_mono hZ).trans he.subset) ha
  intro hy
  obtain ⟨S,hS,hcl,hir,hh⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (hb.inter (Y.isClosed.preimage hf.continuous))
  letI : Finite S := hS.to_subtype
  let L : S → Subvariety T := fun U => ⟨U.val,hir _ U.property,hcl _ U.property⟩
  have hcov : ∀ x ∈ (Y : Set X), ∃ U, x ∈ (hf.imageClosure (L U) : Set X) := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := he.symm.subset (hy hx)
    have hm : t ∈ B ∩ f ⁻¹' (Y : Set X) := ⟨ht,hx⟩
    rw [hh] at hm
    obtain ⟨U,hU,hu⟩ := hm
    exact ⟨⟨U,hU⟩,subset_closure ⟨t,hu,rfl⟩⟩
  obtain ⟨U,hU⟩ := Cover.one_member Y.isIrreducible _ (fun U => (hf.imageClosure (L U)).isClosed) hcov
  have hu : (L U : Set T) ⊆ B ∩ f ⁻¹' (Y : Set X) := by rw [hh]; exact subset_sUnion_of_mem U.property
  exact ⟨L U,hu.trans inter_subset_left,
    le_antisymm (closure_minimal (image_subset_iff.mpr (hu.trans inter_subset_right)) Y.isClosed) hU⟩

variable [IrreducibleSpace X] [IrreducibleSpace T] {r s : ℕ}
    {V : Variation M r} {W : Variation N s}

theorem domain_imageClosure_of_ranks (hs : M.Smooth) {Z : Subvariety T}
    (hr : ∀ t ∈ (Z : Set T), V.pointOrbitRank (f t) = W.pointOrbitRank t) :
    V.data.a (hf.imageClosure Z) = W.data.a Z := by
  rw [← (V.pullback_ranks hf hs Z).2]
  have he : (V.pullback hf).pointOrbitRank '' (Z : Set T) = W.pointOrbitRank '' (Z : Set T) :=
    image_congr hr
  have h := (V.pullback hf).domain_isGreatest Z
  rw [he] at h
  exact h.unique (W.domain_isGreatest Z)

include hf in
theorem finite_optima_of_correspondence (hs : M.Smooth) (ha : IsClosed A) (hb : IsClosed B)
    (he : f '' B = A) (hd : ∀ x, (B ∩ f ⁻¹' {x}).Finite)
    (hr : ∀ t ∈ B, V.pointOrbitRank (f t) = W.pointOrbitRank t)
    (h : (optima W.data.e (inside B)).Finite) : (optima V.data.e (inside A)).Finite := by
  have hdim (Z : Subvariety T) (hZ : Z ∈ inside B) : sdim (hf.imageClosure Z) = sdim Z :=
    hf.dimension_of_finite_fiberIn Z (fun x => (hd x).subset (inter_subset_inter_left _ hZ))
  have hlt : ∀ Z ∈ inside B, ∀ Y ∈ inside B, Z < Y → hf.imageClosure Z < hf.imageClosure Y := by
    intro Z hZ Y hY hz
    refine lt_of_le_of_ne (closure_mono (image_mono hz.le)) ?_
    intro he'
    have hh := sdim_strictMono (N.height_lt_top (whole T)) hz
    rw [← hdim Z hZ,← hdim Y hY,he'] at hh
    exact lt_irrefl _ hh
  have hh (Z : Subvariety T) (hZ : Z ∈ inside B) : (V.data.e ∘ hf.imageClosure) Z = W.data.e Z := by
    change V.data.a (hf.imageClosure Z) - sdim (hf.imageClosure Z) = W.data.a Z - sdim Z
    rw [hf.domain_imageClosure_of_ranks hs (fun t ht => hr t (hZ ht)),hdim Z hZ]
  have hi := optima_subset_image hf.imageClosure V.data.e (hf.imageClosure_inside ha hb he) hlt
  refine (h.image hf.imageClosure).subset (hi.trans (image_mono ?_))
  rintro Z ⟨hZ,hopt⟩
  refine ⟨hZ,fun Y hY hz => ?_⟩
  rw [← hh Z hZ,← hh Y hY]
  exact hopt Y hY hz

end ZilberPink.Coordinates.ProjectiveModel.RegularInCharts
