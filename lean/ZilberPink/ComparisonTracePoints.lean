import ZilberPink.ComparisonTraceQuotient
import ZilberPink.PointSectorExceptional
import ZilberPink.IsogenyHeightBits

/-!
# Marked heights at arithmetic points and intrinsic height witnesses

The hypotheses measure tensors of one fixed format only at points,
in a reference marking. The variation being measured may differ
from the one defining the exceptional points.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Precision IntegralImages
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {hs : M.Smooth} {z : X} {A : Set X}

variable {F : Mat r →ₗ[ℂ] Mat s}

theorem LoopMap.moving_intrinsic_of_mark (h : V.LoopMap W z F) (D : W.MonodromySplit hs z) (u : X) :
    ∃ d : ℕ, ∀ (Z : Subvariety X) (t : V.GenericMark u Z), D.moving.variation.intrinsicHeight Z ≤ (2+t.height)^d :=
  intrinsic_of_end_quotient hs (h.end_quotient D) u

def MarkedPointBits (V : Variation M r) (A : Set X) : Prop :=
  ∃ (z : X) (H : ℕ → ℕ), Subpower atTop H id ∧ ∀ᶠ b : ℕ in atTop, ∀ x ∈ A,
    let Z := M.pointsOf (fun _ => x) 0
    Z ∈ M.chartBounded b → ∃ t : V.GenericMark z Z, t.height ≤ 2^H b

theorem HasHeightComparison.markedPointBits (h : V.HasHeightComparison) (hM : M.StableOverAlgebraics) (A : Set X) :
    V.MarkedPointBits A := by
  obtain ⟨z,d,hd⟩ := V.hasHeightComparison_iff_marked_height.mp h
  refine ⟨z,fun b => bandBits b * (2*d),(subpower_bandBits tendsto_id).mul (subpower_const tendsto_id _),?_⟩
  filter_upwards [eventually_ge_atTop 2] with b hb x _ Z hZ
  have ha := hM.defined_of_chartBounded hZ
  have hc := (M.chartCost_le_iff ha b).mpr hZ
  obtain ⟨t,ht⟩ := hd Z ha
  refine ⟨t,ht.trans ?_⟩
  refine (Nat.pow_le_pow_left (show 2+M.chartCost Z ≤ b^2 by nlinarith only [hb,hc]) d).trans ?_
  rw [← pow_mul]
  exact Legendre.IsogenyHeight.bits_power _ _

theorem MarkedPointBits.witnesses (h : V.MarkedPointBits A)
    (ht : ∀ u, ∃ d : ℕ, ∀ (Z : Subvariety X) (t : V.GenericMark u Z), W.intrinsicHeight Z ≤ (2+t.height)^d) :
    W.HasPointHeightWitnesses A := by
  obtain ⟨z,H,hH,hb⟩ := h
  obtain ⟨d,hd⟩ := ht z
  refine ⟨fun b => (3+H b)*d,((subpower_const tendsto_id 3).add tendsto_id hH).mul (subpower_const tendsto_id _),?_⟩
  filter_upwards [hb] with b hb Y hY _ x hx hc
  let Z := M.pointsOf (fun _ => x) 0
  obtain ⟨t,he⟩ := hb _ (hY.1.1 hx) hc
  refine ⟨Z,mem_singleton _,W.domain_mono (show Z ≤ Y from singleton_subset_iff.mpr hx),(hd Z t).trans ?_⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have hp : 1 ≤ 2^(H b) := one_le_pow₀ (by decide)
  exact (show 2+t.height ≤ 3*2^(H b) by omega).trans (mul_pow_le (by decide) 3 _)

theorem LoopMap.moving_witnesses (h : V.LoopMap W z F) (D : W.MonodromySplit hs z)
    (hM : M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics M.chow A)
    (hb : V.MarkedPointBits (A ∩ {x | D.moving.variation.pointOrbitRank x + 2 ≤ D.moving.variation.data.a (whole X)})) :
    D.moving.variation.HasPointHeightWitnesses A :=
  HasPointHeightWitnesses.of_orbit_drop hM hA (hb.witnesses (h.moving_intrinsic_of_mark D))

end
end ZilberPink.Coordinates.Variation
