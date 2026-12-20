import ZilberPink.ComparisonTransportPath
import ZilberPink.ComparisonTransportSector
import ZilberPink.ComparisonClosureMoving

/-!
# Height comparison under rational Hodge representations

On stable models the comparison holds on the full target
variation. For the quantitative estimate, a single path
carries both systems to a fixed reference.
-/

namespace ZilberPink.Coordinates.Variation.LocalHodgeRepresentation

open Set Tensor IntegralImages
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} (h : V.LocalHodgeRepresentation W) (hs : M.Smooth)
include h hs

theorem path_height :
    ∃ (z : X) (d : ℕ), ∀ (x : X) (γ : Path (M.point x) (M.point z)),
      pointBasisHeight W.weight W.label (W.transportedFrame γ).val ≤
        (2+pointBasisHeight V.weight V.label (V.transportedFrame γ).val)^d := by
  obtain ⟨z,φ,hr,ht⟩ := h.transported hs
  let p := W.testFormat
  obtain ⟨d,hd⟩ := basisHeight_map (fderiv ℂ φ 1).toLinearMap V.weight V.label p.1 p.2
  refine ⟨z,d,fun x γ => ?_⟩
  have hm := hr.restrict (pointGroup_le _ _ _ (V.rational_genericGroup hs z) (V.torus_transportedFrame γ))
  exact hd (V.polarized_transportedFrame γ) (W.polarized_transportedFrame γ)
    (hm.map_lieSpace (V.transportedFrame γ).property (W.transportedFrame γ).property (ht x γ))

theorem arithmetic_mark (hM : M.StableOverAlgebraics) :
    ∃ (z : X) (d : ℕ), ∀ (Z : Subvariety X), Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      ∃ t : W.GenericMark z Z, t.height ≤ (2+M.chartCost Z+V.intrinsicHeight Z)^d := by
  obtain ⟨z,d,hd⟩ := h.path_height hs
  obtain ⟨N,hN⟩ := V.exists_path_of_intrinsic_height hs hM z
  refine ⟨z,(3+(N+1))*d,fun Z hZ => ?_⟩
  obtain ⟨x,hx,hv⟩ := (V.group_isGreatest Z).1
  have hw := W.group_of_max_orbit_smooth hs hx (h.max_of_max hs hx (V.orbit_of_max_group_smooth hs hx hv))
  obtain ⟨γ,hγ⟩ := hN Z hZ x hx hv
  let t : W.GenericMark z Z := ⟨x,hx,hw,W.transportChange γ,W.transportChange_integral γ,W.transportChange_isometry γ⟩
  refine ⟨t,(hd x γ).trans ?_⟩
  let b := 2+M.chartCost Z+V.intrinsicHeight Z
  have hb : 2 ≤ b := by unfold b; omega
  have he : (2+M.chartCost Z)^N*V.intrinsicHeight Z ≤ b^(N+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right ..) _) (Nat.le_add_left ..)
  have hp : 1 ≤ b^(N+1) := one_le_pow₀ (by omega)
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  exact (show 2+pointBasisHeight V.weight V.label (V.transportedFrame γ).val ≤ 3*b^(N+1) by omega).trans
    (mul_pow_le hb 3 _)

theorem intrinsic_bound (hM : M.StableOverAlgebraics) :
    ∃ d : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      W.intrinsicHeight Z ≤ (2+M.chartCost Z+V.intrinsicHeight Z)^d := by
  obtain ⟨z,d,hd⟩ := h.arithmetic_mark hs hM
  obtain ⟨c,hc⟩ := W.intrinsicHeight_le_mark hs z
  refine ⟨c+d,fun Z hZ => ?_⟩
  obtain ⟨t,ht⟩ := hd Z hZ
  exact (hc Z t).trans ((Nat.mul_le_mul_left _ ht).trans (mul_pow_le (by omega) c d))

theorem heightComparison (hM : M.StableOverAlgebraics) (hv : V.HasHeightComparison) : W.HasHeightComparison := by
  obtain ⟨z,d,hd⟩ := h.arithmetic_mark hs hM
  obtain ⟨N,hN⟩ := hv.polynomial hs
  apply W.hasHeightComparison_iff_marked_height.mpr
  refine ⟨z,(2+(N+1))*d,fun Z hZ => ?_⟩
  obtain ⟨t,ht⟩ := hd Z hZ
  refine ⟨t,ht.trans ?_⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  let b := 2+M.chartCost Z
  have hk (k) (h : k ≤ N+1) : b^k ≤ b^(N+1) := Nat.pow_le_pow_right (by unfold b;omega) h
  have hle := (hN Z hZ).trans (hk N (by omega))
  have hb := hk 1 (by omega)
  rw [pow_one] at hb
  exact (show b+V.intrinsicHeight Z ≤ 2*b^(N+1) by omega).trans (mul_pow_le (by unfold b;omega) 2 _)

end
end ZilberPink.Coordinates.Variation.LocalHodgeRepresentation

namespace ZilberPink.Coordinates.ModelObj

theorem HeightPowers.representation {S : ModelObj} {w v : ℤ} {U : WeightedVariation S.M w} {W : WeightedVariation S.M v}
    (h : S.HeightPowers U) (hS : S.M.StableOverAlgebraics) (hq : U.V.LocalHodgeRepresentation W.V) : S.HeightPowers W := by
  intro k
  have ht := WeightedVariation.representation_ofFn hq (origin.slot_regular S k)
  rw [List.ofFn_eq_map,List.ofFn_eq_map] at ht
  exact ht.heightComparison (origin.power S k).smooth (origin.power_stable S origin_stable hS k) (h k)

end ZilberPink.Coordinates.ModelObj
