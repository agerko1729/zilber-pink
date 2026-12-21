import ZilberPink.BKUReturnPointExact

/-!
# Arithmetic joint finiteness from short independent lists

After choosing a short detecting list, remove terms that
contribute no orbit dimension. Removing one further term
lowers the excess by at most one. Thus points above the
first strict threshold are detected on a shorter list.
-/

namespace ZilberPink.Coordinates.RankOneProducts

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {hb : B.M.StableOverAlgebraics} {Y : Subvariety B.X}
    (h : ShortPointTest) (hY : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X))
local notation "W" => WeightedVariation B.M 0

include h hY in
private theorem independent_bound (L : List W) (hL : ∀ U ∈ L, Origin hb U)
    (hs : (L.length : ℤ) ≤ 2 * (sdim Y + 1)) (hr : (sum L).V.data.a Y = (L.length : ℤ)) :
    (sum L).V.BoundsArithmeticPoints Y := by
  induction L with
  | nil =>
    refine ⟨∅,isClosed_empty,fun hn => Y.isIrreducible.1.ne_empty (subset_empty_iff.mp hn),?_⟩
    intro x _ _ hx
    have hh : 0 ≤ (sum ([] : List W)).V.pointOrbitRank x := Filtered.rank_nonneg _ _
    have hd : 0 ≤ sdim Y := Int.natCast_nonneg _
    rw [Variation.source_defect_sdim,hr,List.length_nil] at hx
    omega
  | cons U L ih =>
    have hl : ∀ V ∈ L, Origin hb V := fun V hv => hL V (List.mem_cons_of_mem _ hv)
    have hd := domain_le_length L (Y := Y) (fun V hv => (V.V.domain_mono (le_whole _)).trans (hl V hv).small)
    have hu := (U.V.domain_mono (le_whole Y)).trans (hL U (List.mem_cons_self ..)).small
    have he := rank_cons_le U L Y
    have ht := h.exact_origin (U :: L) hL hY hs hr
    rw [List.length_cons] at hr hs
    have hk : (sum L).V.data.a Y = (L.length : ℤ) := by omega
    obtain ⟨D,hD,hn,hsub⟩ := ih hl (by omega) hk
    have hc := Legendre.TriangleCusp.bounds_join ⟨hD,hn⟩ ⟨isClosed_closure,ht⟩
    refine ⟨_,hc.1,hc.2,fun x hx ha hq => ?_⟩
    by_cases hx' : (sum L).V.pointOrbitRank x < (sum L).V.data.e Y
    · exact .inl (hsub x hx ha hx')
    right
    refine subset_closure ⟨hx,(hb.singleton_iff_algebraicPoint x).mp ha,?_⟩
    have hm : (sum L).V.data.a (point x) ≤ (sum (U :: L)).V.data.a (point x) :=
      (MovingField.right U (sum L)).orbit_le _
    rw [Variation.domain_point,Variation.domain_point] at hm
    rw [Variation.source_defect_sdim,hk] at hx'
    rw [Variation.source_defect_sdim,hr] at hq
    rw [List.length_cons]
    omega

include h hY in
theorem ShortPointTest.bound (L : List W) (hL : ∀ U ∈ L, Origin hb U) : (sum L).V.BoundsArithmeticPoints Y := by
  apply PointExcess.not_dense_iff.mp
  intro hd
  have h₀ : 0 ≤ sdim Y := Int.natCast_nonneg _
  obtain ⟨K,_,hK,hs,hk⟩ := IrreducibleFactors.short_dense L (n := (sdim Y).toNat) (by omega) hd
  have hh : ∀ U ∈ K, Origin hb U := fun U hu => hL U (hK hu)
  obtain ⟨J,hJ,hj,he⟩ := exists_independent_list K (Y := Y)
    (fun U hu => (U.V.domain_mono (le_whole _)).trans (hh U hu).small)
  have ht := hJ.length_le
  obtain ⟨D,hD,hn,hsub⟩ := independent_bound h hY J (fun U hu => hh U (hJ.subset hu)) (by omega) hj
  have hbound : (sum K).V.BoundsArithmeticPoints Y := by
    refine ⟨D,hD,hn,fun x hx ha hr => hsub x hx ha ?_⟩
    rw [Variation.source_defect_sdim,he,rank_eq_at_of_sublist hJ he hx] at hr
    exact hr
  exact PointExcess.not_dense_iff.mpr hbound hk

theorem jointTest_iff_short_points : JointTest ↔ ShortPointTest := by
  refine ⟨fun h => (jointTest_iff_filling_points.mp h).short,fun h => jointTest_iff_origin_points.mpr ?_⟩
  rintro B hb _ ⟨L,hL,rfl⟩
  exact h.bound B.M.definedOverAlgebraics_univ L hL

theorem jointTest_iff_finite_lists : JointTest ↔
    ∀ (A : ModelObj) (_ : A.M.StableOverAlgebraics) (L : List (WeightedVariation A.M 0)),
      (∀ U ∈ L, U.V.data.a (whole A.X) ≤ 1) → (sum L).V.FiniteOptima := by
  constructor
  · intro hA A ha L hL
    exact finite_of_joint ha (hA A ha 0 L (fun U hu => .inl (hL U hu)))
  intro hA
  apply jointTest_iff_origin_points.mpr
  rintro A ha _ ⟨L,hL,rfl⟩
  have ho := hA A ha L (fun U hu => (hL U hu).small)
  exact (Variation.boundsDrops_of_finite (ho _ (whole A.X).isClosed)).arithmeticPoints

theorem ShortPointTest.finiteOptima (h : ShortPointTest) (hb : B.M.StableOverAlgebraics)
    {w : ℤ} (L : List (WeightedVariation B.M w))
    (hL : ∀ U ∈ L, U.V.data.a (whole B.X) ≤ 1 ∨ U.V.data.p (whole B.X) = 0) :
    (sum L).V.FiniteOptima :=
  finite_of_joint hb (jointTest_iff_short_points.mpr h B hb w L hL)

end
end ZilberPink.Coordinates.RankOneProducts
