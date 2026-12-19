import Mathlib.Topology.Homotopy.Lifting

/-!
# Indexing every sheet along a simply connected embedded chart
-/

namespace ZilberPink.SheetReturns

open Set
open scoped Topology
noncomputable section

variable {X Y T : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
variable (p : X → Y) (f : C(T,Y))

def Lift := {g : C(T,X) // p ∘ g = f}

namespace Lift
variable {p f}

def atPoint (t : T) (g : Lift p f) : {x : X // p x = f t} := ⟨g.1 t,congrFun g.2 t⟩

theorem bijective [SimplyConnectedSpace T] [LocPathConnectedSpace T] (hp : IsCoveringMap p) (t : T) :
    Function.Bijective (atPoint (p:=p) (f:=f) t) := by
  constructor
  · intro x y h
    obtain ⟨g,hg,hu⟩ := hp.existsUnique_continuousMap_lifts f t (x.1 t) (congrFun x.2 t)
    exact Subtype.ext ((hu _ ⟨rfl,x.2⟩).trans (hu _ ⟨congrArg Subtype.val h.symm,y.2⟩).symm)
  intro x
  obtain ⟨g,⟨hg,hu⟩,-⟩ := hp.existsUnique_continuousMap_lifts f t x.val x.property
  exact ⟨⟨g,hu⟩,Subtype.ext hg⟩

theorem window (g : Lift p f) (hp : IsLocalHomeomorph p) (hf : Topology.IsInducing f) :
    ∃ W : Set X, IsOpen W ∧ ∀ t x, p x = f t → (x ∈ W ↔ x = g.1 t) := by
  let S := {x : X | ∀ t, p x = f t → x = g.1 t}
  refine ⟨interior S,isOpen_interior,fun t x he => ⟨fun hx => interior_subset hx t he,?_⟩⟩
  rintro rfl
  obtain ⟨V,hV,hv,hi⟩ := hp.isLocallyInjective (g.1 t)
  obtain ⟨U,hU,hu⟩ := hf.isOpen_iff.mp (hV.preimage g.1.continuous)
  have ht : f t ∈ U := show t ∈ f ⁻¹' U from hu.symm ▸ hv
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hV.mem_nhds hv,(hU.preimage hp.continuous).mem_nhds (show p (g.1 t) ∈ U from he.symm ▸ ht)] with y hy hy' z hz
  have h' : z ∈ f ⁻¹' U := show f z ∈ U from hz ▸ hy'
  exact hi hy (show z ∈ g.1 ⁻¹' V from hu ▸ h') (hz.trans (congrFun g.2 z).symm)

end Lift
end
end ZilberPink.SheetReturns
