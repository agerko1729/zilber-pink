import ZilberPink.OrbitComponentProduct
import ZilberPink.AAGRestriction
import ZilberPink.MTBlock

/-!
# Pulling a finite covering back along a coordinate map
-/

namespace ZilberPink.SheetReturns

open Coordinates Set Filter Separation Precision.DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q : ℕ} {π : Fin n → Fin q} {b : ℕ}
open HodgeSum Topology

namespace CoordinateCover
variable (C : CoordinateCover π b) {m : ℕ} (S : Set (Vec m)) (f : Vec m → Vec n)

def pullTotal : Set (Vec (m+q)) :=
  {v | left v ∈ S ∧ right v ∈ C.total ∧ right v ∘ π = f (left v)}

def pull (hf : ContinuousOn f S) (hm : MapsTo f S C.base) : CoordinateCover (Fin.castAdd q : Fin m → Fin (m+q)) b := by
  let V := C.pullTotal S f
  let F : S → C.base := fun x => ⟨f x,hm x.2⟩
  let i : C(S,S × C.base) := ⟨fun x => (x,F x),
    continuous_id.prodMk ((continuousOn_iff_continuous_restrict.mp hf).subtype_mk _)⟩
  let a : V → S := fun x => ⟨left x.val,x.2.1⟩
  let e : V → C.total := fun x => ⟨right x.val,x.2.2.1⟩
  have ha : Continuous a := by
    have h : Continuous (fun x : V => left x.val) := continuous_pi fun t =>
      (continuous_apply (Fin.castAdd q t)).comp continuous_subtype_val
    exact h.subtype_mk _
  have he : Continuous e := by
    have h : Continuous (fun x : V => right x.val) := continuous_pi fun t =>
      (continuous_apply (Fin.natAdd m t)).comp continuous_subtype_val
    exact h.subtype_mk _
  let j : C(V,S × C.total) := ⟨fun x => (a x,e x),ha.prodMk he⟩
  let u := fun x : S × C.total => Fin.append x.1.val x.2.val
  have hu : Continuous u := by
    refine continuous_pi fun t => ?_
    cases t using Fin.addCases with
    | left t =>
      simp only [u,Fin.append_left]
      exact (continuous_apply t).comp (continuous_subtype_val.comp continuous_fst)
    | right t =>
      simp only [u,Fin.append_right]
      exact (continuous_apply t).comp (continuous_subtype_val.comp continuous_snd)
  have hji : u ∘ j = Subtype.val := funext fun x => ext_vec (left_append ..) (right_append ..)
  have hj : IsEmbedding j := IsEmbedding.of_comp j.continuous hu (hji.symm ▸ IsEmbedding.subtypeVal)
  have hi : IsEmbedding i := IsEmbedding.of_comp i.continuous continuous_fst IsEmbedding.id
  have hp (x : V) : C.p (e x) = F (a x) := Subtype.ext ((C.projects _).trans x.2.2.2)
  have hr : range j = Prod.map id C.p ⁻¹' range i := by
    ext t
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨a x,Prod.ext rfl (hp x).symm⟩
    rintro ⟨x,hx⟩
    have h₁ : x = t.1 := congrArg Prod.fst hx
    have h₂ : F t.1 = C.p t.2 := h₁ ▸ congrArg Prod.snd hx
    have h : u t ∈ V := by
      change left (u t) ∈ S ∧ right (u t) ∈ C.total ∧ right (u t) ∘ π = f (left (u t))
      simp only [u,left_append,right_append]
      exact ⟨t.1.property,t.2.property,(C.projects _).symm.trans (congrArg Subtype.val h₂.symm)⟩
    exact ⟨⟨u t,h⟩,Prod.ext (Subtype.ext (left_append ..)) (Subtype.ext (right_append ..))⟩
  have hc : IsCoveringMap a := PathCover.covering_restriction (C.product S) hj hi
    (fun x => Prod.ext rfl (hp x)) hr
  have hs : Function.Surjective a := by
    intro y
    obtain ⟨w,hw⟩ := C.surjective (F y)
    have h : (y,w) ∈ range j := hr.symm ▸ (show Prod.map id C.p (y,w) ∈ range i from ⟨y,Prod.ext rfl hw.symm⟩)
    obtain ⟨x,hx⟩ := h
    exact ⟨x,congrArg Prod.fst hx⟩
  have ht (y : S) : (a ⁻¹' {y}).Finite ∧ (a ⁻¹' {y}).ncard ≤ b := by
    have h : e '' (a ⁻¹' {y}) ⊆ C.p ⁻¹' {F y} := by
      rintro _ ⟨x,hx,rfl⟩
      exact (hp x).trans (congrArg F hx)
    have hh : InjOn e (a ⁻¹' {y}) := fun _ h₁ _ h₂ h => hj.injective (Prod.ext (h₁.trans h₂.symm) h)
    refine ⟨((C.finite _).subset h).of_finite_image hh,?_⟩
    rw [← hh.ncard_image]
    exact (ncard_le_ncard h (C.finite _)).trans (C.bound _)
  exact ⟨S,V,a,fun _ => rfl,hc,hs,fun y => (ht y).1,fun y => (ht y).2⟩

end CoordinateCover
end
end ZilberPink.SheetReturns
