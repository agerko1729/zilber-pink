import ZilberPink.DiskAdelicIntegrals

/-!
# Product formula and absolute integrability on a single space of places
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

open FunctionField MeasureTheory Filter
namespace Adelic
variable {n d : ℕ}
open scoped ENNReal

variable {L : Type} [Field L] [Algebra (K n) L] [FiniteDimensional (K n) L] {P : Distribution n} (S : System P L)

theorem log_product {x : L} (hx : x ≠ 0) :
    Integrable (fun v => Real.log (absolute S v x)) (measure P (Module.finrank (K n) L)) ∧
    (∫ v, Real.log (absolute S v x) ∂(measure P (Module.finrank (K n) L))) = 0 := by
  classical
  let f := fun v => Real.log (absolute S v x)
  have he (i) : f ∘ complexPlace i =ᵐ[P.μ] fun z => Real.log ‖S.σ z i x‖ := by
    filter_upwards [S.lists] with z hz
    exact congrArg Real.log (at_complex S hz i x)
  have hi i : Integrable (f ∘ complexPlace i) P.μ := (S.log_integrable i x).congr (he i).symm
  obtain ⟨s,hs,hh⟩ := S.product_formula hx
  have hs' (p) (hp : p ∉ s) (i) : f (discretePlace (some p) i) = 0 := by
    change Real.log ((S.val (some p)).value i x) = 0
    rw [hs p hp,Real.log_one]
  have hsup : Function.support (fun p => P.weight p * ∑ i, f (discretePlace (some p) i)) ⊆ (s:Set (ZPoly n)) := by
    intro p hp
    by_contra hn
    exact hp (by simp only [hs' p hn,Finset.sum_const_zero,mul_zero])
  obtain ⟨ha,hb⟩ := of_sheets P (f:=f) (measurable_value S x).log hi
    ((show ∀ᶠ p : ZPoly n in cofinite, p ∉ s from s.finite_toSet.compl_mem_cofinite).mono hs')
  refine ⟨ha,?_⟩
  have hu : (fun z => ∑ i, f (complexPlace i z)) =ᵐ[P.μ] fun z => ∑ i, Real.log ‖S.σ z i x‖ := by
    filter_upwards [S.lists] with z hz
    exact Finset.sum_congr rfl fun i _ => congrArg Real.log (at_complex S hz i x)
  rw [finsum_eq_sum_of_support_subset _ hsup,integral_congr_ae hu] at hb
  exact hb.trans ((congrArg (fun a : ℝ => a / Module.finrank (K n) L) hh).trans (zero_div _))

theorem log_two :
    (∫ v, Real.log (max 1 (absolute S v 2)) ∂(measure P (Module.finrank (K n) L))) = Real.log 2 := by
  let f := fun v => Real.log (max 1 (absolute S v 2))
  have he (i) : f ∘ complexPlace i =ᵐ[P.μ] fun _ => Real.log 2 := by
    filter_upwards [S.lists] with z hz
    change Real.log (max 1 (absolute S (complexPlace i z) 2)) = Real.log 2
    rw [at_complex S hz,show S.σ z i 2 = 2 from map_ofNat (hz.toMap i) 2]
    norm_num
  have hi i : Integrable (f ∘ complexPlace i) P.μ := (integrable_const _).congr (he i).symm
  have ho (p) (i) : f (discretePlace p i) = 0 := by
    have h' : (S.val p).value i 2 ≤ 1 := by
      rw [show (2:L) = 1+1 by norm_num]
      simpa only [map_one,max_self] using (S.val p).nonarch i 1 1
    change Real.log (max 1 ((S.val p).value i 2)) = 0
    rw [max_eq_left h',Real.log_one]
  obtain ⟨-,hb⟩ := of_sheets P (f:=f) (measurable_const.max (measurable_value S 2)).log hi (.of_forall fun _ => ho _)
  have h (i) : (∫ z, f (complexPlace i z) ∂P.μ) = Real.log 2 := by
    change (∫ z, (f ∘ complexPlace i) z ∂P.μ) = Real.log 2
    rw [integral_congr_ae (he i),integral_const,probReal_univ,one_smul]
  rw [integral_finsetSum (f:=fun i z => f (complexPlace i z)) _ (fun i _ => hi i)] at hb
  simp only [h,ho,Finset.sum_const_zero,mul_zero,finsum_zero,add_zero,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hb
  exact hb.trans (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'))

end Adelic
end FieldCover
end
end ZilberPink.Precision.DiskMoments
