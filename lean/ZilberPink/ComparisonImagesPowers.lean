import ZilberPink.ComparisonOrbitMarkings
import ZilberPink.EllipticFactorPower

/-!
# Marked elliptic blocks in actual external powers
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : T → X}

def UpperCharts.pullback (U : UpperCharts M) (h : N.RegularInCharts M f) : UpperCharts N where
  patch i := f ⁻¹' U.patch (f i)
  covers x := U.covers (f x)
  openPatch i x hi := h.preimage_near (U.openPatch (f i) (f x) hi)
  change i j x := U.change (f i) (f j) (f x)
  id_change i x hi := U.id_change (f i) (f x) hi
  cocycle i j k x hi hj hk := U.cocycle (f i) (f j) (f k) (f x) hi hj hk
  locallyConstant i j x hi hj := h.preimage_near (U.locallyConstant (f i) (f j) (f x) hi hj)
  det i j x hi hj := U.det (f i) (f j) (f x) hi hj
  value i x := U.value (f i) (f x)
  pos i x hi := U.pos (f i) (f x) hi
  analytic i d g hg hi := U.analytic (f i) d (f ∘ g) (h.preservesPlots hg) hi
  mobius i j x hi hj := U.mobius (f i) (f j) (f x) hi hj

end
end ZilberPink.Coordinates

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates Factors
noncomputable section

variable {X I : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}

theorem marked_joint (W : Fin d → WeightedVariation M 1) (U : Fin d → I → UpperCharts M)
    (h : ∀ i, ∃ Q, ∀ x, MarkedBlocks (W i).V Q x (fun j => (U i j).value x x)) :
    ∃ Q, ∀ x, MarkedBlocks (joint W).V Q x (fun j : Fin d × I => (U j.1 j.2).value x x) := by
  induction d with
  | zero =>
    refine ⟨0,fun x => ?_⟩
    apply (marked_empty (joint W).weight Fin.elim0).reindex Prod.fst
    · exact fun i => i.elim0
    exact fun i => i.1.elim0
  | succ d ih =>
    let A := fun j : Fin d => W j.succ
    have he : joint W = (W 0).plus (joint A) := by unfold joint; rw [List.ofFn_succ]; rfl
    rw [he]
    obtain ⟨P,hP⟩ := h 0
    obtain ⟨R,hR⟩ := ih A (fun j => U j.succ) (fun j => h j.succ)
    refine ⟨HodgeSum.block P R,fun x => ?_⟩
    let f : Fin (d+1) × I → I ⊕ (Fin d × I) := fun p =>
      Fin.cases (Sum.inl p.2) (fun j => Sum.inr (j,p.2)) p.1
    have hf : Function.Surjective f := by
      rintro (i | ⟨j,i⟩)
      · exact ⟨(0,i),rfl⟩
      exact ⟨(j.succ,i),rfl⟩
    apply ((hP x).directSum (hR x) ((W 0).weight.trans (joint A).weight.symm)).reindex f hf
    rintro ⟨i,k⟩
    induction i using Fin.cases <;> rfl

variable (D B : ModelObj) {W : WeightedVariation B.M 1} {Q : Matrix (Fin W.r) (Fin W.r) ℚ}

def externalCharts (U : I → UpperCharts B.M) (k : ℕ) (i : Fin k × I) : UpperCharts (D.power B k).M :=
  (U i.2).pullback (D.slot_regular B k i.1)

theorem marked_power (U : I → UpperCharts B.M) (hU : ∀ x, MarkedBlocks W.V Q x (fun i => (U i).value x x))
    (k : ℕ) : ∃ R, ∀ x, MarkedBlocks (D.joint B W k).V R x (fun i => (externalCharts D B U k i).value x x) := by
  have he : D.joint B W k = joint (fun i => WeightedVariation.pullback (D.slot_regular B k i) W) := by
    unfold ModelObj.joint ModelObj.slotList joint
    rw [List.ofFn_eq_map]
  rw [he]
  exact marked_joint _ (fun i j => (U j).pullback (D.slot_regular B k i)) fun i => ⟨Q,fun x => hU (D.slot B k i x)⟩

end
end ZilberPink.Legendre.IsogenyHeight
