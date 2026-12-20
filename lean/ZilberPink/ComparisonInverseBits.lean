import ZilberPink.ComparisonInverseLie
import ZilberPink.ComparisonPullbackPoints
import ZilberPink.ComparisonGraphGerm

/-!
# Transferring the pointwise bit estimate

Only the arithmetic points in the prescribed subset are
tested. The bit budget can increase by a constant multiple
and a logarithmic term in the chart budget.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter IntegralImages Tensor Precision
noncomputable section

variable {S : ModelObj} {r s : ℕ} {V : Variation S.M r} {W : Variation S.M s} {A : Set S.X}
    (hS : S.M.StableOverAlgebraics)
include hS

theorem MarkedPointBits.of_path (hv : V.MarkedPointBits A) {z : S.X} {d : ℕ}
    (he : ∀ (x : S.X) (γ : Path (S.M.point x) (S.M.point z)),
      pointBasisHeight W.weight W.label (W.transportedFrame γ).val ≤
        (2+pointBasisHeight V.weight V.label (V.transportedFrame γ).val)^d) :
    W.MarkedPointBits A := by
  obtain ⟨y,H,hH,hb⟩ := hv
  obtain ⟨c,hc⟩ := V.intrinsicHeight_le_mark S.smooth y
  obtain ⟨k,hk⟩ := V.exists_path_of_intrinsic_height S.smooth hS z
  let B := fun b => bandBits b*(2*k)+(c+H b)
  have hB : Subpower atTop B id :=
    ((subpower_bandBits tendsto_id).mul (subpower_const tendsto_id _)).add tendsto_id
      ((subpower_const tendsto_id _).add tendsto_id hH)
  refine ⟨z,fun b => (3+B b)*d,((subpower_const tendsto_id 3).add tendsto_id hB).mul (subpower_const tendsto_id _),?_⟩
  filter_upwards [hb,eventually_ge_atTop 2] with b hb h₂ x hx Z hZ
  obtain ⟨t,ht⟩ := hb x hx hZ
  have ha := hS.defined_of_chartBounded hZ
  have hl := (S.M.chartCost_le_iff ha b).mpr hZ
  obtain ⟨γ,hγ⟩ := hk Z ha x (mem_singleton x) (Legendre.CM.maximal_at_singleton V x)
  let u : W.GenericMark z Z := ⟨x,mem_singleton x,Legendre.CM.maximal_at_singleton W x,
    W.transportChange γ,W.transportChange_integral γ,W.transportChange_isometry γ⟩
  have hm : V.intrinsicHeight Z ≤ 2^(c+H b) :=
    (hc Z t).trans ((Nat.mul_le_mul_left _ ht).trans (mul_pow_le (by decide) c _))
  have hd : (2+S.M.chartCost Z)^k ≤ 2^(bandBits b*(2*k)) := by
    refine (Nat.pow_le_pow_left (show 2+S.M.chartCost Z ≤ b^2 by nlinarith only [h₂,hl]) k).trans ?_
    rw [← pow_mul]
    exact Legendre.IsogenyHeight.bits_power _ _
  have hle : pointBasisHeight V.weight V.label (V.transportedFrame γ).val ≤ 2^(B b) := by
    rw [show B b = bandBits b*(2*k)+(c+H b) from rfl,pow_add]
    exact hγ.trans (Nat.mul_le_mul hd hm)
  refine ⟨u,(he x γ).trans ?_⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have hp : 1 ≤ 2^(B b) := one_le_pow₀ (by decide)
  exact (show 2+pointBasisHeight V.weight V.label (V.transportedFrame γ).val ≤ 3*2^(B b) by omega).trans
    (mul_pow_le (by decide) 3 _)

theorem MarkedPointBits.representation (hv : V.MarkedPointBits A) (hr : V.LocalHodgeRepresentation W) :
    W.MarkedPointBits A := by
  obtain ⟨z,d,hd⟩ := hr.path_height S.smooth
  exact hv.of_path hS hd

theorem LocalHodgeRepresentation.markedPointBits_iff (hr : V.LocalHodgeRepresentation W)
    (hd : V.data.g (whole S.X) = W.data.g (whole S.X)) : V.MarkedPointBits A ↔ W.MarkedPointBits A := by
  obtain ⟨z,d,he⟩ := hr.reverse_path_height hd
  exact ⟨fun h => h.representation hS hr,fun h => h.of_path hS he⟩

theorem MarkedPointBits.of_nonmeagre (hv : V.MarkedPointBits A)
    (hr : ¬ IsMeagre (S.M.value ⁻¹' {x | V.RepresentsAt W x})) : W.MarkedPointBits A :=
  hv.representation hS (.of_nonmeagre hr)

theorem MarkedPointBits.of_loopMap (hv : V.MarkedPointBits A) {z : S.X} (hw : W.FullMonodromyLie S.smooth z)
    {F : Mat r →ₗ[ℂ] Mat s} (h : V.LoopMap W z F) : W.MarkedPointBits A := by
  obtain ⟨D⟩ := W.exists_monodromySplit_smooth S.smooth z
  have hd : W.data.g (whole S.X) = D.moving.variation.data.g (whole S.X) := by
    rw [hw.group_dimension z,D.fullLie.group_dimension z,D.rank_at,D.moving_rank_at]
  apply ((W.endSubsystem_representation S.smooth z D.moving).markedPointBits_iff hS hd).mpr
  exact hv.representation hS (V.representation_endomorphisms.trans (h.end_quotient D).representation)

end
end ZilberPink.Coordinates.Variation
