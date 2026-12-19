import ZilberPink.OrbitComponentLabels

/-!
# Continuing a marked lift within a prescribed region
-/

namespace ZilberPink.SheetReturns

open Coordinates Set Filter Separation Precision.DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q : ℕ} {π : Fin n → Fin q} {b : ℕ}

namespace CoordinateCover

def above (C : CoordinateCover π b) (S : Set (Vec n)) := {v ∈ C.total | v ∘ π ∈ S}

theorem joined_lift (C : CoordinateCover π b) {S : Set (Vec n)} (hS : S ⊆ C.base)
    (z : C.total) {y : Vec n} (h : JoinedIn S (z.val ∘ π) y) :
    ∃ w : C.total, w.val ∘ π = y ∧ JoinedIn (C.above S) z.val w.val := by
  obtain ⟨γ,hγ⟩ := h
  let q : C(unitInterval,C.base) := ⟨fun t => ⟨γ t,hS (hγ t)⟩,γ.continuous.subtype_mk _⟩
  have hq : q 0 = C.p z := Subtype.ext (γ.source.trans (C.projects z).symm)
  let L := C.covering.liftPath q z hq
  have he (t) : (L t).val ∘ π = γ t :=
    (C.projects _).symm.trans (congrArg Subtype.val (congrFun (C.covering.liftPath_lifts q z hq) t))
  let δ : Path z (L 1) := ⟨L,C.covering.liftPath_zero ..,rfl⟩
  exact ⟨L 1,(he 1).trans γ.target,δ.map continuous_subtype_val,
    fun t => ⟨(L t).property,(he t).symm ▸ hγ t⟩⟩

end CoordinateCover
end
end ZilberPink.SheetReturns

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns Set
variable {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}
    {π : Fin n → Fin q} {b : ℕ} {E : CoeffField} {C : CoordinateCover π b}

namespace FineSheet
variable (F : N.FineSheet a j R) (hb : MapsTo F.lift (ball (x a ∘ j) R) C.base)
    {S : Set (Vec n)} {z : C.total}

theorem exists_joined_label (hS : S ⊆ C.base) (h : JoinedIn S (z.val ∘ π) (x a)) :
    ∃ i : F.labels C hb, JoinedIn (C.above S) z.val (F.atCenter hb i).val := by
  obtain ⟨w,he,h⟩ := C.joined_lift hS z h
  let t : ball (x a ∘ j) R := ⟨_,mem_ball_self F.pos⟩
  obtain ⟨i,hi,_⟩ := C.fiber (F.chart C hb) t w.property (he.trans F.center.symm)
  exact ⟨i,show JoinedIn _ _ (i.val t).val from hi.symm ▸ h⟩

theorem joined_sheet (h : MapsTo F.lift (ball (x a ∘ j) R) S) (i : F.labels C hb)
    {v : Vec q} (hv : v ∈ F.sheets C hb i) : JoinedIn (C.above S) (F.atCenter hb i).val v := by
  obtain ⟨t,rfl⟩ := hv
  haveI : ContractibleSpace (ball (x a ∘ j) R) := (convex_ball _ _).contractibleSpace ⟨t.val,t.2⟩
  let p := (PathConnectedSpace.joined (⟨_,mem_ball_self F.pos⟩ : ball (x a ∘ j) R) t).somePath
  refine ⟨p.map (continuous_subtype_val.comp i.val.continuous),fun s => ⟨(i.val (p s)).property,?_⟩⟩
  change (i.val (p s)).val ∘ π ∈ S
  rw [F.label_projects hb]
  exact h (p s).property

theorem mem_of_joinedIn [NumberField E] [PreconnectedSpace C.base] (hc : ArithmeticPiece E C.total)
    (hr : ∀ y ∈ C.base, ∃ d, ComplexGerms.RegularAt C.base y d) (i t : F.labels C hb)
    (hi : JoinedIn (C.above S) z.val (F.atCenter hb i).val)
    (ht : JoinedIn (C.above S) z.val (F.atCenter hb t).val) :
    t ∈ F.arithmeticLabels hb E i :=
  F.mem_of_joined hb hc hr i t ((hi.symm.trans ht).mono (show C.above S ⊆ C.total from fun _ h => h.1)).joined_subtype

end FineSheet
end
end ZilberPink.Precision.Locus.MaximalSystem
