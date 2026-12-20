import ZilberPink.CMSweepStep
import ZilberPink.TriangleCuspPoints

/-!
# From arithmetic points to arithmetic subvarieties on rational opens

The test is universal in integral variations of weight one. Only
inputs and point drops defined over the algebraic numbers are tested.
The conclusion includes all arithmetic subvarieties, for the same
class of variations and inputs.
-/

namespace ZilberPink.Coordinates.CMSweep

open Set AffinePrincipal AffinePrincipal.Incidence Legendre.TriangleCusp
noncomputable section

def ArithmeticPointBound : Prop :=
  ∀ (d : ℕ) (q : RatPol d) (hq : q ≠ 0) (V : WeightedVariation (openObj q hq).M 1) (Y : Subvariety (openObj q hq).X),
    Chow.DefinedOverAlgebraics (openObj q hq).M.chow (Y : Set _) → V.V.BoundsArithmeticPoints Y

theorem ArithmeticPointBound.zero (h : ArithmeticPointBound) : Through 0 := by
  intro d q hq V Y ha
  let S := openObj q hq
  obtain ⟨D,hd,hn,he⟩ := h d q hq V Y ha
  refine ⟨D,hd,hn,fun Z hz hk hZ ht x hx => ?_⟩
  have hc : point x = Z := by
    by_contra hn
    have h' := sdim_strictMono S.smooth.1 (lt_of_le_of_ne (show point x ≤ Z from singleton_subset_iff.mpr hx) hn)
    rw [S.point_dim] at h'
    omega
  rw [← hc] at hZ ht
  rw [Variation.source_defect_point] at ht
  exact he x (hz hx) hZ ht

variable {d : ℕ} {q : RatPol d} {hq : q ≠ 0}

theorem exists_varies {Z : Subvariety (openObj q hq).X} (h : 0 < sdim Z) :
    ∃ j, Varies (scalar q hq j) Z := by
  obtain ⟨x,hx⟩ := Z.isIrreducible.1
  by_contra! he
  have hh : Z ≤ point x := by
    intro y hy
    exact scalar_ext q hq fun j => Classical.byContradiction fun hn => he j ⟨y,hy,x,hx,hn⟩
  have hk := (sdim_strictMono (openObj q hq).smooth.1).monotone hh
  rw [(openObj q hq).point_dim] at hk
  omega

theorem Through.succ {k : ℕ} (h : Through k) : Through (k+1) := by
  intro d q hq V Y ha
  let S := openObj q hq
  obtain ⟨D,hD,hd,hsub⟩ := h d q hq V Y ha
  have hh (j : Fin d) : ∃ E : Set S.X, IsClosed E ∧ ¬(Y : Set _) ⊆ E ∧ ∀ Z ≤ Y,
      sdim Z ≤ (k:ℤ)+1 → Chow.DefinedOverAlgebraics S.M.chow (Z : Set _) →
      V.V.data.e Z < V.V.data.e Y → Varies (scalar q hq j) Z → (Z : Set _) ⊆ E := by
    by_cases hv : Varies (scalar q hq j) Y
    · obtain ⟨x,hx⟩ := Y.isIrreducible.1
      let n := (V.V.data.a Y).toNat + 1
      obtain ⟨A,hA⟩ := exists_cut q hq j n x
      exact cut_step A h V ⟨x,hx,hA⟩ ha hv (by dsimp only [n]; omega)
    exact ⟨D,hD,hd,fun _ hz _ _ _ he => (hv (he.mono hz)).elim⟩
  choose E hE he he' using hh
  have hb := bounds_join ⟨hD,hd⟩ (bounds_union (fun j => ⟨hE j,he j⟩))
  refine ⟨_,hb.1,hb.2,fun Z hZ hk hz ht => ?_⟩
  by_cases hm : sdim Z ≤ (k:ℤ)
  · exact (hsub Z hZ hm hz ht).trans subset_union_left
  obtain ⟨j,hj⟩ := exists_varies (Z:=Z) (by omega)
  exact (he' j Z hZ (by omega) hz ht hj).trans ((subset_iUnion E j).trans subset_union_right)

theorem ArithmeticPointBound.through (h : ArithmeticPointBound) (k : ℕ) : Through k := by
  induction k with
  | zero => exact h.zero
  | succ k ih => exact ih.succ

theorem ArithmeticPointBound.drops (h : ArithmeticPointBound)
    (V : WeightedVariation (openObj q hq).M 1) (Y : Subvariety (openObj q hq).X)
    (ha : Chow.DefinedOverAlgebraics (openObj q hq).M.chow (Y : Set _)) : V.V.BoundsArithmeticDrops Y := by
  obtain ⟨D,hD,hn,he⟩ := h.through (sdim Y).toNat d q hq V Y ha
  refine ⟨(Y : Set _) ∩ D,Y.isClosed.inter hD,lt_of_le_of_ne inter_subset_left
    (fun he => hn (he.ge.trans inter_subset_right)),fun Z hz hh ht x hx => ⟨hz hx,?_⟩⟩
  have hm := (sdim_strictMono (openObj q hq).smooth.1).monotone hz
  exact he Z hz (by omega) hh ht hx

theorem arithmeticPointBound_iff : ArithmeticPointBound ↔
    ∀ (d : ℕ) (q : RatPol d) (hq : q ≠ 0) (V : WeightedVariation (openObj q hq).M 1) (Y : Subvariety (openObj q hq).X),
      Chow.DefinedOverAlgebraics (openObj q hq).M.chow (Y : Set _) → V.V.BoundsArithmeticDrops Y := by
  refine ⟨fun h _ _ _ V Y ha => h.drops V Y ha,fun h d q hq V Y ha => ?_⟩
  obtain ⟨D,hD,hn,he⟩ := h d q hq V Y ha
  exact ⟨D,hD,hn.not_ge,fun x hx hX ht => he (point x) (singleton_subset_iff.mpr hx) hX
    (by rwa [Variation.source_defect_point]) rfl⟩

end
end ZilberPink.Coordinates.CMSweep
