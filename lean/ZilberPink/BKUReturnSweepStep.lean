import ZilberPink.BKUReturnSweepDetector

/-!
# Arithmetic point tests and arbitrary arithmetic competitors

Adapt the dimension induction of CMSweepStep to a family that
admits translated elliptic detectors. Only the whole smooth
base of each admissible system is used for the point test.
-/

namespace ZilberPink.Coordinates.RankOneProducts.SweepFamily

open Set WeightedVariation Legendre.TriangleCusp CMSweep MovingField
noncomputable section
variable (C : SweepFamily) {B : ModelObj}

def PointTest : Prop :=
  ∀ (B : ModelObj) (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M 0),
    C.accepts hb W → W.V.BoundsArithmeticPoints (whole B.X)

def Through (k : ℕ) : Prop :=
  ∀ (B : ModelObj) (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M 0),
    C.accepts hb W → RationalSweep.Bound W.V (whole B.X) k

variable {C} {k : ℕ} {hb : B.M.StableOverAlgebraics} {Y : Subvariety B.X} {n : ℕ}

private theorem step (h : C.Through k) (F : SweepChart hb n Y)
    (V : WeightedVariation F.piece.B.M 0) (hV : C.accepts F.stable V)
    (hn : V.V.data.a (whole F.piece.B.X) < n) : RationalSweep.Bound V.V (whole F.piece.B.X) (k+1) := by
  let A := F.piece.B
  let R := whole A.X
  obtain ⟨D,hD,hd,hsub⟩ := h A F.stable V hV
  have hh (i : Fin A.n) : ∃ E : Set A.X, IsClosed E ∧ ¬(R : Set A.X) ⊆ E ∧
      ∀ Z ≤ R, sdim Z ≤ (k:ℤ) + 1 → Chow.DefinedOverAlgebraics A.M.chow (Z : Set A.X) →
      V.V.data.e Z < V.V.data.e R → Varies (F.π i) Z → (Z : Set A.X) ⊆ E := by
    by_cases hv : Varies (F.π i) R
    swap
    · exact ⟨D,hD,hd,fun _ hz _ _ _ he => (hv (he.mono hz)).elim⟩
    obtain ⟨j,U,hU,hu⟩ := F.detector C i V hV hv hn
    obtain ⟨E,hE,he,hs⟩ := h A F.stable U hU
    refine ⟨E,hE,he,fun Z hz hk ha ht hv' => ?_⟩
    apply sweep F.stable (F.parameter_regular i j) (F.coord_act i j) ha (F.parameter_varies i j hv') hE
    intro T hT hdim ha' hm
    have hdT := sdim_strictMono A.smooth.1 hT
    apply hs T (hT.le.trans hz) (by omega) ha'
    have hz' : (pullback (F.parameter_regular i j) ellipticEnd).V.data.a T = 0 := by
      rw [←F.letter_eq]
      exact (Variation.endomorphisms_orbit _ T).trans (letter_zero _ _ (F.regular i) j hm)
    have hv'' := hu Z hz T hT.le hz' hdim
    exact sub_neg.mp (hv''.trans_lt (sub_neg.mpr ht))
  choose E hE he he' using hh
  have hbound := bounds_join ⟨hD,hd⟩ (bounds_union (fun i => ⟨hE i,he i⟩))
  refine ⟨_,hbound.1,hbound.2,fun Z hZ hk ha ht => ?_⟩
  by_cases hm : sdim Z ≤ (k:ℤ)
  · exact (hsub Z hZ hm ha ht).trans subset_union_left
  obtain ⟨j,hj⟩ := F.exists_varies (Z := Z) (by omega)
  exact (he' j Z hZ hk ha ht hj).trans ((subset_iUnion E j).trans subset_union_right)

theorem Through.bound_succ (h : C.Through k) {V : WeightedVariation B.M 0} (hv : C.accepts hb V)
    (hY : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) :
    RationalSweep.Bound V.V Y (k+1) := by
  let n := (V.V.data.a Y).toNat + 1
  obtain ⟨F⟩ := exists_sweepChart hb n hY
  apply RationalSweep.of_piece F.piece V.V F.stable hb F.act
  apply step h F (pullback F.piece.regular V) (C.pull F.stable hb F.piece.regular F.act V hv)
  change (V.V.pullback F.piece.regular).data.a (whole _) < (n : ℤ)
  rw [(V.V.pullback_ranks _ B.smooth _).2,F.piece.image_of_whole]
  dsimp only [n]
  omega

theorem PointTest.through (h : C.PointTest) (k : ℕ) : C.Through k := by
  induction k with
  | zero => exact fun B hb W hW => (RationalSweep.zero_iff _ _).mpr (h B hb W hW)
  | succ k ih => exact fun B _ _ hW => ih.bound_succ hW B.M.definedOverAlgebraics_univ

theorem PointTest.competitors (h : C.PointTest) {W : WeightedVariation B.M 0} (hw : C.accepts hb W) :
    ArithmeticCompetitors W.V := by
  apply (arithmeticCompetitors_iff hb _).mpr
  intro Y hY
  apply (RationalSweep.bound_iff _ _).mp
  intro k
  obtain ⟨D,hd,hn,hs⟩ := (h.through k).bound_succ hw hY
  exact ⟨D,hd,hn,fun Z hz hh => hs Z hz (by omega)⟩

end
end ZilberPink.Coordinates.RankOneProducts.SweepFamily
