import ZilberPink.EACover
import ZilberPink.ComponentAction

/-!
# Optimality over the closure of the image

Under a relative dimension inequality, a source optimum
projects to an optimum for the induced problem. It is
a component of the inverse image of its projection.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.RegularInCharts

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T} (hf : M.RegularInCharts N f)
    (Y Z : Subvariety X)

def LiftsDimensions : Prop :=
  ∀ C : Subvariety T, hf.imageClosure Z ≤ C → C ≤ hf.imageClosure Y →
    ∃ W : Subvariety X, Z ≤ W ∧ W ≤ Y ∧ hf.imageClosure W ≤ C ∧
      sdim C - sdim (hf.imageClosure Z) ≤ sdim W - sdim Z

def exceptional : Set X :=
  closure (⋃ (Z : Subvariety X) (_ : Z ≤ Y) (_ : ¬ hf.LiftsDimensions Y Z), (Z : Set X))

theorem exceptional_le : hf.exceptional Y ⊆ (Y : Set X) :=
  closure_minimal (iUnion_subset fun _ => iUnion_subset fun h => iUnion_subset fun _ => h) Y.isClosed

theorem liftsDimensions_of_not_subset (hz : Z ≤ Y) (hn : ¬ (Z : Set X) ⊆ hf.exceptional Y) :
    hf.LiftsDimensions Y Z := by
  by_contra h
  exact hn (fun _ hx => subset_closure (mem_iUnion.mpr ⟨Z,mem_iUnion.mpr ⟨hz,mem_iUnion.mpr ⟨h,hx⟩⟩⟩))

variable {Y Z} [IrreducibleSpace X] [IrreducibleSpace T] {r : ℕ} (V : Variation N r) (hs : N.Smooth)

include hs

theorem optimal_image (hZ : Z ∈ optima (V.pullback hf).data.e (inside (Y : Set X)))
    (hl : hf.LiftsDimensions Y Z) :
    hf.imageClosure Z ∈ optima V.data.e (inside (hf.imageClosure Y : Set T)) := by
  refine ⟨closure_mono (image_mono hZ.1),?_⟩
  intro C hc hlt
  obtain ⟨W,hw,hy,he,hd⟩ := hl C hlt.le hc
  have ht := sdim_strictMono hs.1 hlt
  have hzw : Z < W := lt_of_le_of_ne hw (by rintro rfl; omega)
  have h := hZ.2 W hy hzw
  change (V.pullback hf).data.a Z - sdim Z < (V.pullback hf).data.a W - sdim W at h
  rw [(V.pullback_ranks hf hs Z).2,(V.pullback_ranks hf hs W).2] at h
  have ha := V.domain_mono he
  change V.data.a (hf.imageClosure Z) - sdim (hf.imageClosure Z) < V.data.a C - sdim C
  omega

theorem optimal_component (hZ : Z ∈ optima (V.pullback hf).data.e (inside (Y : Set X))) :
    Z ∈ maximalMembers (inside ((Y : Set X) ∩ f ⁻¹' (hf.imageClosure Z : Set T))) := by
  refine ⟨fun x hx => ⟨hZ.1 hx,subset_closure ⟨x,hx,rfl⟩⟩,?_⟩
  intro W hw hlt
  have he : hf.imageClosure W ≤ hf.imageClosure Z :=
    closure_minimal (image_subset_iff.mpr (fun _ h => (hw h).2)) (hf.imageClosure Z).isClosed
  have hd := sdim_strictMono (M.height_lt_top (whole X)) hlt
  have h := hZ.2 W (fun _ h => (hw h).1) hlt
  change (V.pullback hf).data.a Z - sdim Z < (V.pullback hf).data.a W - sdim W at h
  rw [(V.pullback_ranks hf hs Z).2,(V.pullback_ranks hf hs W).2] at h
  have ha := V.domain_mono he
  omega

end ZilberPink.Coordinates.ProjectiveModel.RegularInCharts
