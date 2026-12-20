import ZilberPink.ComparisonLatticePaths
import ZilberPink.LiftPairIntegral
import ZilberPink.SPJointPowers

/-!
# Sums of polarized Hodge isogenies

One common scalar for the pairings suffices for arbitrary sums
of simultaneous pullbacks. On a smooth irreducible base a single
choice of scalar propagates from a jointly generic point.
-/

namespace ZilberPink.Coordinates

open HodgeSum
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m r s : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y m} {w : ℤ} {c : ℂ}

theorem RationalChange.ScalesPairing.block {P Q : Matrix (Fin r) (Fin r) ℚ}
    {R S : Matrix (Fin s) (Fin s) ℚ} {e : RationalChange r} {f : RationalChange s}
    (h : e.ScalesPairing P Q c) (g : f.ScalesPairing R S c) :
    (e.blockChange f).ScalesPairing (block P R) (block Q S) c := by
  intro v u
  simp only [blockChange,pairing_block,left_mulVec,right_mulVec,h (left v) (left u),g (right v) (right u),mul_add]

theorem RationalChange.TorusMatch.block {a b : Fin r → ℤ} {d k : Fin s → ℤ}
    {A B : Mat r} {C D : Mat s} {e : RationalChange r} {f : RationalChange s}
    (h : e.TorusMatch w a A w b B) (g : f.TorusMatch w d C w k D)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hC : C.det ≠ 0) (hD : D.det ≠ 0) :
    (e.blockChange f).TorusMatch w (Fin.append a d) (block A C) w (Fin.append b k) (block B D) := by
  intro t ht
  simp only [blockChange,torus_block _ _ _ hA hC,torus_block _ _ _ hB hD,block_mul,h t ht,g t ht]

namespace WeightedVariation

inductive IsogenyAtScale (c : ℂ) : WeightedVariation M w → WeightedVariation M w → Prop where
  | mk {r : ℕ} (A B : Variation M r) (hA : A.weight = w) (hB : B.weight = w)
      (h : ∀ x, ∃ e : RationalChange r, e.ScalesPairing (A.Q x) (B.Q x) c ∧
        e.TorusMatch w A.label (A.H x x) w B.label (B.H x x)) :
      IsogenyAtScale c ⟨r,A,hA⟩ ⟨r,B,hB⟩

namespace IsogenyAtScale

variable {V W U T : WeightedVariation M w}

theorem of_pointwise [IrreducibleSpace X] (hs : M.Smooth) {A B : Variation M r}
    (hA : A.weight = w) (hB : B.weight = w) (h : A.PolarizedIsogenies B) :
    ∃ c : ℂ, c ≠ 0 ∧ IsogenyAtScale c ⟨r,A,hA⟩ ⟨r,B,hB⟩ := by
  letI := M.pathConnected_points
  obtain ⟨z,e,c,hp⟩ := h.path hs
  refine ⟨c,hp.nonzero,mk A B hA hB (fun x => ?_)⟩
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  obtain ⟨he,ht⟩ := hp.along γ
  rw [hA,hB] at ht
  exact ⟨_,he,ht⟩

theorem empty (M : ProjectiveModel X n) (w : ℤ) : IsogenyAtScale c (empty M w) (empty M w) := by
  refine mk _ _ rfl rfl (fun _ => ⟨1,fun u v => ?_,fun t _ => ?_⟩)
  · simp [pairing]
  simp

theorem plus (h : IsogenyAtScale c V W) (g : IsogenyAtScale c U T) :
    IsogenyAtScale c (V.plus U) (W.plus T) := by
  cases h with
  | mk A B hA hB h =>
    cases g with
    | mk C D hC hD g =>
      apply mk
      intro x
      obtain ⟨e,he,he'⟩ := h x
      obtain ⟨f,hf,hf'⟩ := g x
      exact ⟨e.blockChange f,he.block hf,he'.block hf' (A.polarized _ _ (A.covers x)).basis
        (B.polarized _ _ (B.covers x)).basis (C.polarized _ _ (C.covers x)).basis (D.polarized _ _ (D.covers x)).basis⟩

theorem pullback (h : IsogenyAtScale c V W) {f : Y → X} (hf : N.RegularInCharts M f) :
    IsogenyAtScale c (V.pullback hf) (W.pullback hf) := by
  cases h with
  | mk A B hA hB h => exact mk (A.pullback hf) (B.pullback hf) hA hB (fun x => h (f x))

theorem sum {L K : List (WeightedVariation M w)} (h : List.Forall₂ (IsogenyAtScale c) L K) :
    IsogenyAtScale c (sum L) (sum K) := by
  induction h with
  | nil => exact empty M w
  | cons h _ ih => exact h.plus ih

theorem joint (D B : ModelObj) {V W : WeightedVariation B.M w} (h : IsogenyAtScale c V W) (k : ℕ) :
    IsogenyAtScale c (D.joint B V k) (D.joint B W k) := by
  unfold ModelObj.joint ModelObj.slotList
  generalize List.finRange k = L
  induction L with
  | nil => exact empty _ _
  | cons i L ih => exact (h.pullback (D.slot_regular B k i)).plus ih

end IsogenyAtScale
end WeightedVariation
end
end ZilberPink.Coordinates
