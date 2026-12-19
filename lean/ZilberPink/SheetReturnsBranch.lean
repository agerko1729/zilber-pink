import ZilberPink.SheetReturnsField

/-!
# Automatic realization of the sheet hypotheses on a full polydisk
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns

variable {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n}
    {π : Fin n → Fin q} {b : ℕ} {E : CoeffField} {P : PrimeChart.Spec q}

namespace FineSheet
variable {R : ℝ} (F : N.FineSheet a j R) (C : CoordinateCover π b)
    (hb : Set.MapsTo F.lift (ball (x a ∘ j) R) C.base)

def chart : C(ball (x a ∘ j) R,C.base) :=
  ⟨fun z => ⟨F.lift z,hb z.property⟩,(continuousOn_iff_continuous_restrict.mp F.analytic.continuousOn).subtype_mk _⟩

theorem chart_embedding : Topology.IsEmbedding (F.chart C hb) := by
  let h := fun y : C.base => y.val ∘ j
  have hh : Continuous h := continuous_pi fun i => (continuous_apply (j i)).comp continuous_subtype_val
  have he : h ∘ (F.chart C hb) = Subtype.val := funext fun z => F.projects _ z.2
  have hi : Topology.IsInducing (h ∘ (F.chart C hb)) := by rw [he]; exact Topology.IsInducing.subtypeVal
  exact ⟨Topology.IsInducing.of_comp (F.chart C hb).continuous hh hi,fun u v e =>
    Subtype.ext ((congrFun he u).symm.trans ((congrArg h e).trans (congrFun he v)))⟩

def labels := C.Labels (F.chart C hb)

def sheets : F.labels C hb → Set (Vec q) := C.sheet (F.chart C hb)

theorem finite_labels : Nonempty (F.labels C hb) ∧ Finite (F.labels C hb) ∧ Nat.card (F.labels C hb) ≤ b :=
  C.labels _ F.pos

theorem sheets_disjoint {i k : F.labels C hb} (h : i ≠ k) : Disjoint (F.sheets C hb i) (F.sheets C hb k) :=
  C.disjoint _ (F.chart_embedding C hb).injective h

theorem of_covering (hc : C.Presented E P)
    (hm : ∀ v ∈ PrimeChart.locus P, v ∘ π ∈ PrimeChart.locus (N.prime a))
    {U : Set (Vec (dimension N.s))} (hu : U ⊆ ball (x a ∘ j) R) :
    ∃ W, F.Cover E P π U (F.sheets C hb) W b := by
  choose W ho he using fun i : F.labels C hb => hc.window (F.chart_embedding C hb).isInducing i
  refine ⟨W,hm,fun v _ => hc.count v,ho,?_,?_⟩
  · intro i z hz
    let t : ball (x a ∘ j) R := ⟨z,hu hz⟩
    exact ⟨_,⟨hc.prime (i.val t).property,(he i t).1⟩,
      (C.projects _).symm.trans (congrArg Subtype.val (congrFun i.2 t))⟩
  intro i z hz v hv hv'
  let t : ball (x a ∘ j) R := ⟨z,hu hz⟩
  exact ⟨t,((he i t).2 _ hv hv').symm⟩

end FineSheet
end
end ZilberPink.Precision.Locus.MaximalSystem
