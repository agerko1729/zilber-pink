import ZilberPink.LoopProjectionDense
import ZilberPink.LoopProjectionSelect
import ZilberPink.LoopProjectionRegular
import ZilberPink.AffineLoopPieces

/-!
# A smooth dominant piece of the lifted incidence set
-/

namespace ZilberPink.Coordinates.LoopProjection

open Function Set Filter
open scoped Topology
noncomputable section

open ProjectiveModel MvPolynomial
variable {X : Type} [TopologicalSpace X]
    {n d k : ℕ} {M : ProjectiveModel X n} (G : M.CoverProjection d)

variable [IrreducibleSpace X] {S : Set (Vec k)} {f : Fin d → Fin k}

private theorem exists_dense_piece {ι : Type} [Finite ι] (L : ι → Set X)
    (h : (⋃ i, closure (L i)) = univ) : ∃ i, Dense (L i) := by
  let E := fun i => closure (L i)
  have hE : (range E).Finite := finite_range E
  obtain ⟨W,hW,hw⟩ := isIrreducible_iff_sUnion_isClosed.mp
    (IrreducibleSpace.isIrreducible_univ X) hE.toFinset
    (by rintro W hw; obtain ⟨i,rfl⟩ := hE.mem_toFinset.mp hw; exact isClosed_closure)
    (by rw [hE.coe_toFinset,sUnion_range,h])
  obtain ⟨i,rfl⟩ := hE.mem_toFinset.mp hW
  exact ⟨i,fun x => hw (mem_univ x)⟩

theorem exists_piece (hS : AffineTest.Test S) (hs : ∀ t ∈ S, t ∘ f ∈ base G)
    (ha : ¬ IsMeagre ((fun t => t ∘ f) '' S)) :
    ∃ (B : ModelObj) (a : B.X → graph G S f) (b : B.X → X),
      Continuous (a ∘ B.M.value) ∧ B.M.RegularInCharts M b ∧ DenseRange b ∧
        ∀ x, b x = M.value (pick G hs (a x)).val := by
  obtain ⟨ι,hι,B,w,hr,hc,_,hw⟩ := (graph_test G S f hS).smooth_pieces
  letI := hι
  let a (i : ι) (x : (B i).X) : graph G S f :=
    ⟨w i x,hw.symm ▸ mem_iUnion.mpr ⟨i,mem_range_self x⟩⟩
  let b := fun i x => M.value (pick G hs (a i x)).val
  have hh : (⋃ i, closure (range (b i))) = univ := by
    apply dense_of_all_sheets G (image_subset_iff.mpr hs) ha
      (isClosed_iUnion_of_finite (fun _ => isClosed_closure))
    intro t ht
    obtain ⟨z,hz⟩ := all_picks G hs ht
    have hz' : z.val ∈ ⋃ i, range (w i) := by rw [← hw]; exact z.property
    obtain ⟨i,x,hx⟩ := mem_iUnion.mp hz'
    refine mem_iUnion.mpr ⟨i,subset_closure ⟨x,?_⟩⟩
    exact congrArg (fun y : source G => M.value y.val)
      ((congrArg (pick G hs) (show a i x = z from Subtype.ext hx)).trans hz)
  obtain ⟨i,hi⟩ := exists_dense_piece (fun i => range (b i)) hh
  refine ⟨B i,a i,b i,(hc i).subtype_mk _,?_,hi,fun _ => rfl⟩
  exact regular_of_embedded_chart (hr i) (Fin.natAdd k)
    (fun y => G.coord_ne _ (pick G hs (a i y)).2) (fun y => (pick_eq G hs (a i y)).2)
end
end ZilberPink.Coordinates.LoopProjection
