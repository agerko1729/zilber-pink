import ZilberPink.OrbitComponentClopen
import ZilberPink.OrbitComponentCover

/-!
# Selecting the arithmetic component of a finite covering

This component can contain several path components. It contains
every point reached by continuing a lift from the marked point.
-/

namespace ZilberPink.SheetReturns

open Coordinates Set Filter Separation Precision.DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q : ℕ} {π : Fin n → Fin q} {b : ℕ}
open ArithmeticPiece Metric

namespace CoordinateCover
variable {C : CoordinateCover π b} {E : CoeffField}

theorem Part.joined (D : C.Part) {x y : C.total} (hx : x.val ∈ D.carrier)
    (h : Joined x y) : y.val ∈ D.carrier := by
  let p := h.somePath
  exact (isPreconnected_range p.continuous).subset_isClopen D.clopen ⟨x,⟨0,p.source⟩,hx⟩ ⟨1,p.target⟩

variable [PreconnectedSpace C.base]

theorem exists_field_part [NumberField E] (h : ArithmeticPiece E C.total)
    (hp : ∀ x ∈ C.total, (localIdeal E C.total x).IsPrime) (x : C.total) :
    ∃ (D : C.Part) (P : PrimeChart.Spec q), D.cover.OverField E P ∧
      Affine.ideal E P = localIdeal E C.total x.val ∧
      ∀ y : C.total, y.val ∈ D.carrier ↔ localIdeal E C.total y.val = localIdeal E C.total x.val := by
  have := hp x.val x.property
  obtain ⟨P,hP⟩ := Affine.exists_prime E (localIdeal E C.total x.val)
  let D : C.Part := ⟨C.total ∩ Affine.Zeros E P,inter_subset_left,h.clopen hp x.2 hP,
    ⟨x.val,x.2,(h.mem_iff hp x.2 hP x.2).mpr rfl⟩⟩
  obtain ⟨h₁,h₂⟩ := h.presentation x.2 hP
  refine ⟨D,P,⟨h₁,h₂⟩,hP,fun y => ?_⟩
  exact ⟨fun hy => (h.mem_iff hp x.2 hP y.2).mp hy.2,fun hy => ⟨y.2,(h.mem_iff hp x.2 hP y.2).mpr hy⟩⟩

namespace Part
variable (D : C.Part) {d : ℕ} {y : Vec d} {r : ℝ} {f : C(ball y r,C.base)}

omit [PreconnectedSpace C.base] in
theorem on_label (i : C.Labels f) {t : ball y r} (h : (i.val t).val ∈ D.carrier) (w : ball y r) :
    (i.val w).val ∈ D.carrier := by
  haveI : ContractibleSpace (ball y r) := (convex_ball _ _).contractibleSpace ⟨t.val,t.2⟩
  exact (isPreconnected_range i.val.continuous).subset_isClopen D.clopen ⟨_,⟨t,rfl⟩,h⟩ ⟨w,rfl⟩

def label (i : C.Labels f) {t : ball y r} (h : (i.val t).val ∈ D.carrier) : D.cover.Labels f :=
  ⟨⟨fun w => ⟨(i.val w).val,D.on_label i h w⟩,
    (continuous_subtype_val.comp i.val.continuous).subtype_mk _⟩,i.2⟩

theorem sheet_label (i : C.Labels f) {t : ball y r} (h : (i.val t).val ∈ D.carrier) :
    D.cover.sheet f (D.label i h) = C.sheet f i := rfl

end Part
end CoordinateCover
end
end ZilberPink.SheetReturns
