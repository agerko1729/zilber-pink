import ZilberPink.MultisectionIndex
import ZilberPink.PeriodRationalImageOpen

/-!
# A surjection between smooth dense opens over the image of a regular map
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Equation

open Coordinates ProjectiveModel Topology
variable {A B : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

structure ImageCore where
  source : SmoothPiece A (whole A.X)
  target : SmoothPiece B (hf.imageClosure (whole A.X))
  map : source.B.X → target.B.X
  regular : source.B.M.RegularInCharts target.B.M map
  onto : Surjective map
  square : target.val ∘ map = f ∘ source.val
  exact_range : range source.val = f ⁻¹' range target.val

theorem exists_imageCore : Nonempty (ImageCore hf) := by
  let Y := hf.imageClosure (whole A.X)
  obtain ⟨W,hw,hn,hs⟩ := hf.exists_open_in_image (whole A.X)
  let V := B.M.goodCoordinates Y (Order.height Y).toNat
  have hv : IsOpen V := B.M.isOpen_goodCoordinates _ _
  let T := W ∩ V
  have ht : IsOpen T := hw.inter hv
  have hy : (T ∩ (Y : Set B.X)).Nonempty := by
    obtain ⟨y,hy,h₁,h₂⟩ := Y.isIrreducible.2 W V hw hv hn
      (inter_comm _ _ ▸ B.M.exists_goodCoordinates Y)
    exact ⟨y,⟨h₁,h₂⟩,hy⟩
  letI := Subtype.irreducibleSpace (SmoothPiece.irreducible_open ht hy)
  let C : ModelObj := ⟨_,B.n,B.M.onOpenClosed ht Y.isClosed,
    (B.M.smooth_on_goodCoordinates ht fun _ h => h.1.2).smooth⟩
  let j := B.M.sameCoordinates_onOpenClosed ht Y.isClosed
  let F : SmoothPiece B Y := ⟨C,Subtype.val,j.regular,IsEmbedding.subtypeVal,T,ht,Subtype.range_val⟩
  have hY (x : A.X) : f x ∈ (Y : Set B.X) := subset_closure ⟨x,mem_univ _,rfl⟩
  let U := f ⁻¹' T
  have ho : IsOpen U := ht.preimage hf.continuous
  have hh : U.Nonempty := by
    obtain ⟨y,ht',hy'⟩ := hy
    obtain ⟨x,_,rfl⟩ := hs ⟨hy',ht'.1⟩
    exact ⟨x,ht'⟩
  letI := A.irreducible_openPart ho hh
  let D := A.openPart ho
  let i := A.M.sameCoordinates_restrictOpen ho
  let H : SmoothPiece A (whole A.X) :=
    ⟨D,Subtype.val,i.regular,IsEmbedding.subtypeVal,U,ho,Subtype.range_val.trans (inter_univ _).symm⟩
  let g : U → ↥(T ∩ (Y : Set B.X)) := fun x => ⟨f x.val,x.property,hY x.val⟩
  refine ⟨⟨H,F,g,j.regular_of_comp (hf.comp i.regular),?_,rfl,?_⟩⟩
  · rintro ⟨y,ht',hy'⟩
    obtain ⟨x,_,rfl⟩ := hs ⟨hy',ht'.1⟩
    exact ⟨⟨x,ht'⟩,rfl⟩
  rw [H.range_val,F.range_val]
  exact Set.ext fun x => ⟨fun h => ⟨h.1,hY x⟩,fun h => ⟨h.1,mem_univ _⟩⟩

end Equation
end
end ZilberPink.Energy.Characters
