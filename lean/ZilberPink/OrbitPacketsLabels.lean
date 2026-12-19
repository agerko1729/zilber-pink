import ZilberPink.OrbitPacketsCover
import ZilberPink.OrbitPacketsGeneric
import ZilberPink.SheetReturnsBranch

/-!
# Projected generic fibers and actual lifts on the covering
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns
variable {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}
    {π : Fin n → Fin q} {b c : ℕ} {E : CoeffField} {P : PrimeChart.Spec q}
    {C : CoordinateCover π b}

def FineSheet.CoverControl (F : N.FineSheet a j R) (S : Set (Vec n)) (c : ℕ) : Prop :=
  (∀ z ∈ ball (x a ∘ j) R, ∃ A : Finset (Vec n), A.card ≤ c ∧ ∀ v ∈ S, v ∘ j = z → v ∈ A) ∧
  ∀ v ∈ S, v ∈ ball (x a) (32*((1+dimension N.s)*R)) → F.lift (v ∘ j) = v

theorem FiberSupport.coverControl (hs : N.FiberSupport a j R E c) (F : N.FineSheet a j R)
    {S : Set (Vec n)} (hm : S ⊆ Affine.relClosure E (PrimeChart.locus (N.prime a))) : F.CoverControl S c := by
  refine ⟨fun z hz => ?_,fun v hv => hs.2 F v (hm hv)⟩
  obtain ⟨A,hA,he⟩ := hs.1 z hz
  exact ⟨A,hA,fun v hv => he v (hm hv)⟩

theorem FineDegree.coverControl {R' : ℝ} (hs : N.FineDegree a j R' c) (F : N.FineSheet a j R) (hr : R ≤ R')
    {S : Set (Vec n)} (hm : S ⊆ PrimeChart.locus (N.prime a)) : F.CoverControl S c := by
  refine ⟨fun z hz => ?_,fun v hv hw => F.recovers v hw fun i hi => ?_⟩
  · obtain ⟨A,hA,he⟩ := hs z (ball_subset_ball hr hz)
    exact ⟨A,hA,fun v hv => he v (hm hv)⟩
  exact hm hv _ ((F.prime_iff _).mpr (fun t ht => F.equations t ht i hi))

theorem FineSheet.CoverControl.count {F : N.FineSheet a j R} (hs : F.CoverControl C.base c) (h : C.OverField E P)
    {z : Vec (dimension N.s)} (hz : z ∈ ball (x a ∘ j) R) :
    ∃ s : Finset (Vec q), s.card ≤ b*c ∧ ∀ v, Affine.Generic E P v → v ∘ π ∘ j = z → v ∈ s := by
  classical
  obtain ⟨A,hA,hA'⟩ := hs.1 z hz
  choose S hS hS' using h.count
  refine ⟨A.biUnion S,?_,fun v hv he => ?_⟩
  · calc
      _ ≤ ∑ y ∈ A, (S y).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ A, b := Finset.sum_le_sum (fun y _ => hS y)
      _ = b * A.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left b hA
  let t : C.total := ⟨v,h.generic v hv⟩
  have ht : v ∘ π ∈ C.base := (C.projects t) ▸ (C.p t).property
  exact Finset.mem_biUnion.mpr ⟨v ∘ π,hA' _ ht he,hS' _ _ hv rfl⟩

variable (F : N.FineSheet a j R) (hb : Set.MapsTo F.lift (ball (x a ∘ j) R) C.base)

theorem FineSheet.label_projects (i : F.labels C hb) (t : ball (x a ∘ j) R) :
    (i.val t).val ∘ π = F.lift t := (C.projects _).symm.trans (congrArg Subtype.val (congrFun i.2 t))

theorem FineSheet.label_lifts (h : C.OverField E P) (i : F.labels C hb) {z}
    (hz : z ∈ ball (x a ∘ j) R) :
    ∃ v ∈ Affine.Zeros E P ∩ F.liftedHits π (F.sheets C hb) i, v ∘ π ∘ j = z := by
  let t : ball (x a ∘ j) R := ⟨z,hz⟩
  have hp := F.label_projects hb i t
  have he : (i.val t).val ∘ π ∘ j = z := (congrArg (fun v => v ∘ j) hp).trans (F.projects _ hz)
  exact ⟨_,⟨h.subset (i.val t).property,⟨t,rfl⟩,by rw [he]; exact hp⟩,he⟩

end
end ZilberPink.Precision.Locus.MaximalSystem
