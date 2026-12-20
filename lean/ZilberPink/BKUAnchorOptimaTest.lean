import ZilberPink.BKUAnchorOptima
import ZilberPink.PairProjectorRational

/-!
# A finiteness test on complex maximal drops with an arithmetic point

In the test on short lists of irreducible factors, consider maximal
strict defect drops on the whole base. Maximality is among all complex
subvarieties. Only those containing a strict point drop defined over
the algebraic numbers are needed.
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (Y : Subvariety B.X)

def anchoredMaxima : Set (Subvariety B.X) :=
  {Z ∈ maximalMembers {T : Subvariety B.X | T ≤ Y ∧ V.data.e T < V.data.e Y} |
    ∃ x ∈ (Z : Set B.X), Chow.DefinedOverAlgebraics B.M.chow {x} ∧ V.pointOrbitRank x < V.data.e Y}

theorem anchoredMaxima_subset (hb : B.M.StableOverAlgebraics)
    (ha : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) :
    V.anchoredMaxima Y ⊆
      {Z ∈ optima V.data.e (inside (Y : Set B.X)) | Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X)} := by
  rintro Z ⟨⟨⟨hle,hd⟩,hm⟩,x,hx,hx',_⟩
  have hz : Z ∈ optima V.data.e (inside (Y : Set B.X)) :=
    ⟨hle,fun T hT hlt => lt_of_not_ge fun hn => hm T ⟨hT,hn.trans_lt hd⟩ hlt⟩
  refine ⟨hz,(V.optimum_defined_iff_contains_neutral hb ha hz).mpr ⟨x,hx,?_⟩⟩
  rw [(hb.envelope_eq_iff (ZilberPink.point x)).mpr hx',V.domain_point]

theorem boundsArithmeticPoints_of_anchoredMaxima (h : (V.anchoredMaxima Y).Finite) :
    V.BoundsArithmeticPoints Y := by
  let S := (fun Z : Subvariety B.X => (Z : Set B.X)) '' V.anchoredMaxima Y
  have hs : S.Finite := h.image _
  have hc : ∀ D ∈ S, IsClosed D := by rintro _ ⟨Z,_,rfl⟩; exact Z.isClosed
  refine ⟨⋃₀ S,?_,?_,?_⟩
  · rw [sUnion_eq_biUnion]
    exact hs.isClosed_biUnion hc
  · intro hy
    rw [←hs.coe_toFinset] at hy
    obtain ⟨D,hD,hYD⟩ := isIrreducible_iff_sUnion_isClosed.mp Y.isIrreducible hs.toFinset
      (fun D hD => hc D (hs.mem_toFinset.mp hD)) hy
    obtain ⟨Z,hZ,rfl⟩ := hs.mem_toFinset.mp hD
    exact hZ.1.1.2.ne (congrArg V.data.e (le_antisymm hZ.1.1.1 hYD))
  intro x hx ha ht
  let T := {Z : Subvariety B.X | Z ≤ Y ∧ V.data.e Z < V.data.e Y}
  have hx' : ZilberPink.point x ∈ T :=
    ⟨singleton_subset_iff.mpr hx,by rwa [V.source_defect_point]⟩
  have inc := sdim_strictMono B.smooth.1
  obtain ⟨Z,hZ,hxz⟩ := exists_maximal_above sdim T (sdim Y)
    (fun _ h => inc.monotone h.1) (fun _ _ _ _ ht => inc ht) hx'
  exact ⟨(Z : Set B.X),⟨Z,⟨hZ,x,hxz rfl,ha,ht⟩,rfl⟩,hxz rfl⟩

end Variation

namespace IrreducibleFactors

open AffinePrincipal WeightedVariation ModelObj

def AnchoredMaximaTest : Prop :=
  ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0), let A := obj (rationalMap d q) (rationalMap_ne hq)
    ∀ (z : A.X) (K : List (WeightedVariation A.M 0)), 0 < d → K.Nodup → K.length ≤ 2 * (d+1) →
      (∀ T ∈ K, Factor (B:=A) z T) → (d:ℤ) < (sum K).V.data.a (whole A.X) →
      ((sum K).V.anchoredMaxima (whole A.X)).Finite

theorem arithmetic_iff_anchoredMaxima : RationalSweep.ArithmeticTest ↔ AnchoredMaximaTest := by
  constructor
  · intro h d q hq A _ K _ _ _ _ _
    have hb : A.M.StableOverAlgebraics := CMSweep.stable_open q hq
    exact (h.finite_arithmetic_optima hb (sum K).V (whole A.X).isClosed).subset
      ((sum K).V.anchoredMaxima_subset _ hb A.M.definedOverAlgebraics_univ)
  intro h
  apply arithmetic_iff.mpr
  intro d q hq A z K hd hK hn hf ha
  exact PointExcess.not_dense_iff.mpr
    ((sum K).V.boundsArithmeticPoints_of_anchoredMaxima _ (h d q hq z K hd hK hn hf ha))

theorem estimate_iff_anchoredMaxima : PairProjector.ArithmeticEstimate ↔ AnchoredMaximaTest :=
  PairProjector.arithmetic_iff_estimate.symm.trans arithmetic_iff_anchoredMaxima

end IrreducibleFactors

end
end ZilberPink.Coordinates
