import ZilberPink.RationalAdvancePath
import ZilberPink.RationalAdvanceSector

/-!
# Projector size on any subvariety containing an arithmetic site

The larger subvariety need not itself be defined over the algebraic numbers.
-/

namespace ZilberPink.Coordinates.RationalAdvance

open Matrix Set Function Filter GradingProjector
open scoped Topology
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

theorem denominator_of_sample (x : B.X) :
    ∃ C N k : ℕ, ∀ (Y : Subvariety B.X) (y : B.X), y ∈ (Y : Set B.X) →
      ∀ (γ : Path (B.M.point y) (B.M.point x)) (U : ℕ), 1 ≤ U →
        (∀ i, (weilForm V.weight V.label (V.Q x) (V.transportedFrame γ).val i i).re ≤ U) →
        lieDenominator V Y ≤ C*(1+U^k*V.intrinsicHeight Y)^N := by
  obtain ⟨b,k,h⟩ := V.polynomial_transported_height B.smooth x
  obtain ⟨c,N,hc⟩ := denominator_of_hodge_height V.weight V.label (V.Q x)
  refine ⟨c*(1+b)^N,N,k,fun Y y hy γ U hU hb => ?_⟩
  obtain ⟨z,hz,hm,P,_⟩ := lieDenominator_spec V Y
  obtain ⟨δ,_,_,ht⟩ := h y γ U (by exact_mod_cast hU) hb Y z hy hz hm
  let η := δ.trans γ
  have hl : Tensor.pointBasisHeight V.weight V.label (V.transportedFrame η).val ≤
      b*U^k*V.intrinsicHeight Y := by exact_mod_cast ht.1
  obtain ⟨P',hp⟩ := transport_projector V η P
  obtain ⟨d,hd,hi,hs⟩ := hc _ (V.polarized_transportedFrame η) P'
  refine (lieDenominator_le V ⟨z,hz,hm,P,d,hd,(hp d).mpr hi,rfl⟩).trans (hs.trans ?_)
  rw [mul_assoc,←mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [add_mul,one_mul,mul_add,mul_one,←mul_assoc]
  omega

theorem denominator_of_site (hM : B.M.StableOverAlgebraics) :
    ∃ N : ℕ, ∀ (Z Y : Subvariety B.X), Z ≤ Y → Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) →
      lieDenominator V Y ≤ (2+B.M.chartCost Z+V.intrinsicHeight Y)^N := by
  let x : B.X := Classical.choice inferInstance
  obtain ⟨d,hd⟩ := exists_marked_sample V B.smooth hM x
  obtain ⟨C,N,k,h⟩ := denominator_of_sample V x
  refine ⟨C+(d*k+1)*N,fun Z Y hle hZ => ?_⟩
  obtain ⟨y,hy,γ,hγ⟩ := hd Z hZ
  have ha := h Y y (hle hy) γ _ (one_le_pow₀ (by omega : 1 ≤ 2+B.M.chartCost Z)) hγ
  rw [←pow_mul] at ha
  exact ha.trans (scale_bound C N (d*k) _ _)


end
end ZilberPink.Coordinates.RationalAdvance
