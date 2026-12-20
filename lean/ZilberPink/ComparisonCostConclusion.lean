import ZilberPink.ComparisonCostHodge
import ZilberPink.ComparisonCostTuple
import ZilberPink.ComparisonCostFlat

/-!
# Short Hodge bases over positive-dimensional arithmetic inputs

In a sum of elliptic systems every point of an orbit-rank-zero
subvariety has short integral Hodge bases measured against the cost
of the subvariety. Only the subvariety must be arithmetic.
-/

namespace ZilberPink.Coordinates.Variation

open Set Tensor
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

/-- One integral marking gives the indicated bounds simultaneously
for all tensor formats. -/
def MarkedBasisBound (Q : Matrix (Fin r) (Fin r) ℚ) (x : X) (h : ℕ → ℕ → ℕ) : Prop :=
  ∃ e : RationalChange r, e.integral ∧
    (∀ u v, pairing Q (e.l.mulVec u) (e.l.mulVec v) = pairing (V.Q x) u v) ∧
    Polarized V.weight V.label Q (e.l * V.H x x) ∧
    ∀ m k, HodgeBasisBound V.weight V.label (e.l * V.H x x) m k (h m k)

variable {V} {Q : Matrix (Fin r) (Fin r) ℚ} {x y : X} {h k : ℕ → ℕ → ℕ}

theorem MarkedBasisBound.mono (hb : V.MarkedBasisBound Q x h) (hk : ∀ m t, h m t ≤ k m t) :
    V.MarkedBasisBound Q x k := by
  obtain ⟨e,hi,hp,hB,h⟩ := hb
  exact ⟨e,hi,hp,hB,fun m t => ⟨(h m t).1.trans (hk m t),fun j hj p => ((h m t).2 j hj p).mono (hk m t)⟩⟩

variable [IrreducibleSpace X] {Z : Subvariety X}

theorem MarkedBasisBound.transfer (hb : V.MarkedBasisBound Q x h) (hs : M.Smooth)
    (hx : x ∈ (Z : Set X)) (hy : y ∈ (Z : Set X))
    (hm : V.dimPointLie x = V.data.g Z) (hg : V.dimPointLie y = V.data.g Z) :
    V.MarkedBasisBound Q y h := by
  obtain ⟨e,hi,hp,hB,h⟩ := hb
  obtain ⟨γ,_,ht⟩ := V.groupPath_to_maximal_smooth hs hy hx hm
  have he := (V.image_eq_iff_label_eq (V.covers y) (V.covers x) hg hm _ (image_subset_iff.mpr ht)).mpr rfl
  let f := e * V.transportChange γ
  have hq (u v) : pairing Q (f.l.mulVec u) (f.l.mulVec v) = pairing (V.Q y) u v := by
    unfold f
    rw [RationalChange.mul_l,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hp]
    exact V.transportChange_isometry γ u v
  refine ⟨f,RationalChange.integral_comp hi (V.transportChange_integral γ),hq,
    (V.polarized y y (V.covers y)).of_rational_isometry hB f hq,fun m k => ⟨(h m k).1,fun j hj p => ?_⟩⟩
  have hh := (V.hodgeAlong_eq γ m j p).symm.trans (V.hodgeAlong_eq_of_group_eq γ he m j p)
  change hodgeVectors _ _ ((V.transportChange γ).l * V.H y y) m j p = _ at hh
  unfold f
  rw [RationalChange.mul_l,mul_assoc,← image_hodgeVectors e hi,hh,image_hodgeVectors e hi]
  exact (h m k).2 j hj p

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Legendre

open Set Coordinates
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {A : Set X}

theorem CM.HasGradeBound.flat_bases (h : CM.HasGradeBound V A) (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    ∃ (Q : Matrix (Fin r) (Fin r) ℚ) (N : ℕ → ℕ → ℕ), ∀ Z ∈ M.arithmeticInside A, V.data.p Z = 0 →
      ∀ y ∈ (Z : Set X), V.MarkedBasisBound Q y (fun m k => (2+M.chartCost Z)^N m k) := by
  obtain ⟨Q,t,ht⟩ := h.short_bases
  obtain ⟨d,hd⟩ := hM.exists_small_point
  refine ⟨Q,fun m k => d*t m k,fun Z hZ hp y hy => ?_⟩
  obtain ⟨x,hx,ha,hb⟩ := hd Z hZ.2
  have hh : V.MarkedBasisBound Q x (fun m k => pointBudget M x ^ t m k) := ht x (hZ.1 hx) ha
  have hg := hh.transfer hs hx hy (V.dimPointLie_eq_of_period_zero_smooth hs hp hx)
    (V.dimPointLie_eq_of_period_zero_smooth hs hp hy)
  apply hg.mono
  intro m k
  rw [pow_mul]
  exact Nat.pow_le_pow_left hb _

namespace Factors

variable {S : ModelObj} {k : ℕ} {W : Fin k → Variation S.M 2} (h : ∀ i, (W i).IsElliptic)
    (hM : S.M.StableOverAlgebraics)

include hM

theorem ellipticSum_zero_bases :
    ∃ (Q : Matrix (Fin (ellipticSum h).r) (Fin (ellipticSum h).r) ℚ) (N : ℕ → ℕ → ℕ),
      ∀ Z : Subvariety S.X, Chow.DefinedOverAlgebraics S.M.chow (Z : Set S.X) →
        (ellipticSum h).V.data.a Z = 0 → ∀ y ∈ (Z : Set S.X),
          (ellipticSum h).V.MarkedBasisBound Q y (fun m j => (2+S.M.chartCost Z)^N m j) := by
  let V := (ellipticSum h).V
  obtain ⟨Q,N,hN⟩ := (ellipticSum_gradeBound h hM).flat_bases S.smooth hM
  refine ⟨Q,N,fun Z hZ ha => hN Z ⟨?_,hZ⟩ ?_⟩
  · intro x hx
    exact le_antisymm (((V.domain_isGreatest Z).2 ⟨x,hx,rfl⟩).trans ha.le) (Filtered.rank_nonneg _ _)
  exact le_antisymm ((V.period_le_domain Z).trans ha.le) (Int.natCast_nonneg _)

theorem ellipticSum_zero_height :
    ∃ N : ℕ, ∀ Z : Subvariety S.X, Chow.DefinedOverAlgebraics S.M.chow (Z : Set S.X) →
      (ellipticSum h).V.data.a Z = 0 → (ellipticSum h).V.intrinsicHeight Z ≤ (2+S.M.chartCost Z)^N :=
  (ellipticSum_gradeBound h hM).point_height.zero_height S.smooth hM

theorem ellipticSum_optimalHeightBound {A : Set S.X} (hA : IsClosed A)
    (ha : ∀ Y ∈ S.M.arithmeticInside A, (ellipticSum h).V.data.a Y ≤ 2) :
    (ellipticSum h).V.OptimalHeightBound A :=
  (ellipticSum_gradeBound h hM).point_height.optimal_of_domain_le_two S.smooth hM hA ha

end Factors
end
end ZilberPink.Legendre
