import ZilberPink.IntegralSheafConstant

/-!
# Local triviality from a frame of sections at the stalks
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace LatticeSheaf

variable {B : TopCat.{0}} {r : ℕ}

namespace Frames

variable {A : B.Sheaf AddCommGrpCat.{0}} (F : Frames A.presheaf r) (i : B) (V : Opens B) (hV : V ≤ F.U i)

theorem readOn_surjective {f : V → Fiber r} (hf : IsLocallyConstant f) : f ∈ Set.range (F.readOn i V hV) := by
  let g := fun x : V => (F.change x i x).mulVec (f x)
  have hg : Flat F.T g := by
    intro x
    have hx := hV x.2
    filter_upwards [(F.U x).isOpen.mem_nhds (F.covers x),F.locallyConstant (F.covers x) hx,
      (constant_iff f).mp hf x] with y hy he ht hu
    change (F.change y i y).mulVec (f ⟨y,hu⟩) = (F.change y x y).mulVec ((F.change x i x).mulVec (f x))
    rw [ht hu,← he,Matrix.mulVec_mulVec,F.cocycle (F.covers y) hy (hV hu)]
  have he : Surjective (F.eval V) := TopCat.Presheaf.app_surjective_of_stalkFunctor_map_bijective F.toFlat V
    (fun x _ => F.stalk_bijective x)
  obtain ⟨s,hs⟩ := he ⟨g,hg⟩
  refine ⟨s,funext fun x => ?_⟩
  have hv := congrArg (fun u : sections F.T V => u.1 x) hs
  change (F.basis x).symm (A.presheaf.germ V x x.2 s) = (F.change x i x).mulVec (f x) at hv
  apply ((F.marking i).fiber (hV x.2)).injective
  change ((F.marking i).fiber (hV x.2)) (((F.marking i).fiber (hV x.2)).symm (A.presheaf.germ V x x.2 s)) = _
  rw [LinearEquiv.apply_symm_apply,← F.agrees _ _ _ (F.covers x) (hV x.2),← hv]
  exact ((F.basis x).apply_symm_apply _).symm

def constantOn : ConstantOn A.presheaf r (F.U i) where
  read := F.readOn i
  inj := F.readOn_injective i
  image U h _ := ⟨fun ⟨s,hs⟩ => hs ▸ F.readOn_constant i U h s,F.readOn_surjective i U h⟩
  res j h s x := congrArg ((F.marking i).fiber (h (j.le x.2))).symm (A.presheaf.germ_res_apply j x x.2 s)

include F in
theorem localSystem : LocalSystem A.presheaf r := fun x => ⟨F.U x,F.covers x,⟨F.constantOn x⟩⟩

end Frames

end LatticeSheaf
end
end ZilberPink.Coordinates
