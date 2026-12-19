import ZilberPink.SheetReturnsLift
import ZilberPink.FineSheet

/-!
# All lifted sheets over a polydisk in coordinates
-/

namespace ZilberPink.SheetReturns

open Coordinates Set Metric
open scoped Topology
noncomputable section

variable {n q d : ℕ} {π : Fin n → Fin q} {b : ℕ}

structure CoordinateCover (π : Fin n → Fin q) (b : ℕ) where
  base : Set (Vec n)
  total : Set (Vec q)
  p : total → base
  projects : ∀ v, (p v).val = v.val ∘ π
  covering : IsCoveringMap p
  surjective : Function.Surjective p
  finite : ∀ v, (p ⁻¹' {v}).Finite
  bound : ∀ v, (p ⁻¹' {v}).ncard ≤ b

namespace CoordinateCover
variable (C : CoordinateCover π b)
variable {y : Vec d} {r : ℝ} (f : C(ball y r,C.base))

def Labels := Lift C.p f

theorem bijective (t : ball y r) : Function.Bijective (Lift.atPoint (p:=C.p) (f:=f) t) := by
  haveI : ContractibleSpace (ball y r) := (convex_ball y r).contractibleSpace ⟨_,t.property⟩
  haveI : LocPathConnectedSpace (ball y r) := isOpen_ball.locPathConnectedSpace
  exact Lift.bijective C.covering t

theorem labels (h : 0 < r) : Nonempty (C.Labels f) ∧ Finite (C.Labels f) ∧ Nat.card (C.Labels f) ≤ b := by
  let t : ball y r := ⟨y,mem_ball_self h⟩
  let e : C.Labels f ≃ (C.p ⁻¹' {f t}) := Equiv.ofBijective _ (C.bijective f t)
  have := (C.finite (f t)).to_subtype
  obtain ⟨v,hv⟩ := C.surjective (f t)
  exact ⟨⟨e.symm ⟨v,hv⟩⟩,Finite.of_injective _ e.injective,(Nat.card_congr e).le.trans (C.bound (f t))⟩

def sheet (i : C.Labels f) : Set (Vec q) := range (Subtype.val ∘ i.val)

theorem fiber (t : ball y r) {v : Vec q} (hv : v ∈ C.total) (hp : v ∘ π = (f t).val) :
    ∃! i : C.Labels f, (i.val t).val = v := by
  have he : C.p ⟨v,hv⟩ = f t := Subtype.ext ((C.projects _).trans hp)
  obtain ⟨i,hi⟩ := (C.bijective f t).2 ⟨⟨v,hv⟩,he⟩
  refine ⟨i,congrArg (fun u => u.1.1) hi,fun j hj => (C.bijective f t).1 ?_⟩
  rw [hi]
  exact Subtype.ext (Subtype.ext hj)

theorem of_sheet {t : ball y r} (hf : Function.Injective f) {v : Vec q} {i : C.Labels f}
    (hv : v ∈ C.sheet f i) (he : v ∘ π = (f t).val) : v = (i.val t).val := by
  obtain ⟨z,rfl⟩ := hv
  have h : f z = f t := (congrFun i.2 z).symm.trans (Subtype.ext ((C.projects _).trans he))
  rw [hf h]
  rfl

theorem disjoint (hf : Function.Injective f) {i j : C.Labels f} (hij : i ≠ j) :
    Disjoint (C.sheet f i) (C.sheet f j) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨t,rfl⟩ hv
  have hp := (C.projects (i.val t)).symm.trans (congrArg Subtype.val (congrFun i.2 t))
  exact hij ((C.bijective f t).1 (Subtype.ext (Subtype.ext (C.of_sheet f hf hv hp))))

end CoordinateCover
end
end ZilberPink.SheetReturns
