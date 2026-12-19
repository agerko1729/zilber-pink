import ZilberPink.DiskFineFields
import ZilberPink.DiskHeightCover

/-!
# Joint height approximation on a finite cover of a moving sheet
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
    {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}
    {E : CoeffField} {P : PrimeChart.Spec q} {π : Fin n → Fin q} {U : Set (Vec (dimension N.s))}
    {b c : ℕ} {ι : Type}

namespace FineSheet

variable (F : N.FineSheet a j R)

structure Cover (E : CoeffField) (P : PrimeChart.Spec q) (π : Fin n → Fin q)
    (U : Set (Vec (dimension N.s))) (T W : ι → Set (Vec q)) (b : ℕ) : Prop where
  maps : ∀ v ∈ PrimeChart.locus P, v ∘ π ∈ PrimeChart.locus (N.prime a)
  count : ∀ v : Vec n, v ∘ j ∈ U → ∃ s : Finset (Vec q), s.card ≤ b ∧
    ∀ t, Affine.Generic E P t → t ∘ π = v → t ∈ s
  opens : ∀ i, IsOpen (W i)
  lifts : ∀ i z, z ∈ U → ∃ v ∈ PrimeChart.locus P ∩ W i, v ∘ π = F.lift z
  inside : ∀ i z, z ∈ U → ∀ v ∈ Affine.Zeros E P ∩ W i, v ∘ π = F.lift z → v ∈ T i

variable {F} {T W : ι → Set (Vec q)} (ho : IsOpen U) (hn : U.Nonempty) (hr : U ⊆ ball (x a ∘ j) R)
    [Nonempty ι] (h : F.Cover E P π U T W b) (hs : N.FiberSupport a j R E c)

include h hn in
theorem Cover.project {v : Vec q} (hv : v ∈ Affine.Zeros E P) :
    v ∘ π ∈ Affine.relClosure E (PrimeChart.locus (N.prime a)) := by
  obtain ⟨z,hz⟩ := hn
  obtain ⟨t,ht,-⟩ := h.lifts (Classical.arbitrary ι) z hz
  exact Affine.project E π h.maps (Affine.contracted E P ⟨t,ht.1⟩ hv)

include h hn hs hr in
theorem Cover.degree (z : Vec (dimension N.s)) (hz : z ∈ U) :
    ∃ s : Finset (Vec q), s.card ≤ b*c ∧ ∀ v, Affine.Generic E P v → v ∘ π ∘ j = z → v ∈ s := by
  classical
  obtain ⟨A,hA,hA'⟩ := hs.1 z (hr hz)
  have hh (y : Vec n) : ∃ S : Finset (Vec q), S.card ≤ b ∧
      ∀ v, Affine.Generic E P v → v ∘ π = y → v ∘ π ∘ j = z → v ∈ S := by
    by_cases hy : y ∘ j ∈ U
    · obtain ⟨S,hS,hS'⟩ := h.count y hy
      exact ⟨S,hS,fun v hv he _ => hS' v hv he⟩
    refine ⟨∅,by simp,fun v _ hv he => ?_⟩
    exact (hy (by rw [← hv,Function.comp_assoc,he]; exact hz)).elim
  choose S hS hS' using hh
  refine ⟨A.biUnion S,?_,fun v hv he => ?_⟩
  · calc
      _ ≤ ∑ y ∈ A, (S y).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ A, b := Finset.sum_le_sum (fun y _ => hS y)
      _ = b * A.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left b hA
  exact Finset.mem_biUnion.mpr ⟨v ∘ π,hA' _ (h.project hn (Affine.generic_mem E P hv)) he,hS' _ _ hv rfl he⟩

include h ho hn hs hr in
theorem Cover.realizes [Finite ι] [NumberField E] (hE : Gaussian.field ≤ E)
    (hm : Affine.HeightSampling E P (π ∘ j)) :
    ∃ e : ℕ, 0 < e ∧ e ≤ b*c*Module.finrank ℚ E ∧ Realizes E (F.liftedHits π T) (π ∘ j) U e := by
  let i : E := ⟨Complex.I,hE (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))⟩
  let V := {v : Vec q | v ∘ π ∈ ball (x a) (32*((1+dimension N.s)*R))}
  have hV : IsOpen V := isOpen_ball.preimage (continuous_pi fun k => continuous_apply (π k))
  rw [mul_comm (b*c)]
  refine Affine.realizes E P (π ∘ j) (i:=i) rfl hm _ (fun i => W i ∩ V) ho hn
    (fun i => (h.opens i).inter hV) ?_ ?_ (b*c) (h.degree hn hr hs)
  · intro j' z hz
    obtain ⟨v,⟨hv,hw⟩,he⟩ := h.lifts j' z hz
    have ht : v ∈ V := by
      change v ∘ π ∈ ball (x a) (32*((1+dimension N.s)*R))
      rw [he]
      exact F.lift_mem (hr hz)
    exact ⟨v,⟨hv,hw,ht⟩,(congrArg (fun w => w ∘ j) he).trans (F.projects z (hr hz))⟩
  intro i v hv hw hz
  have he := (hs.2 F _ (h.project hn hv) hw.2).symm
  exact ⟨h.inside i _ hz _ ⟨hv,hw.1⟩ he,he⟩

end FineSheet
end
end ZilberPink.Precision.Locus.MaximalSystem
