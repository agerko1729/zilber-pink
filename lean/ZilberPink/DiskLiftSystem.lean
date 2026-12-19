import ZilberPink.DiskLiftMeasurable
import ZilberPink.DiskLiftFinite
import ZilberPink.DiskMeasureHeight

/-!
# Lifting the complex and nonarchimedean places to a finite extension
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace FieldCover

open FunctionField MeasureTheory Filter
variable {n : ℕ} {L : Type} [Field L] [Algebra (K n) L]

structure System (P : Distribution n) (L : Type) [Field L] [Algebra (K n) L] where
  σ : Vec n → Table (K n) L
  measurable : Measurable σ
  lists : ∀ᵐ z ∂P.μ, Lists (fun y => arch y z) (σ z)
  val : ∀ v : Option (ZPoly n), Lift L (atPlace v)

variable [FiniteDimensional (K n) L]

theorem exists_system (P : Distribution n) : Nonempty (System P L) := by
  obtain ⟨σ,hm,hσ⟩ := exists_arch (L:=L) P
  exact ⟨⟨σ,hm,hσ,fun v => (exists_lift (atPlace v) (nonarch v)).some⟩⟩

namespace System
variable {P : Distribution n} (A : System P L)

theorem above : ∀ᵐ z ∂P.μ, ∃ (φ : K n →+* ℂ) (a : Above L φ),
    (∀ x, φ x = arch x z) ∧ ∀ i y, a.map i y = A.σ z i y :=
  A.lists.mono fun _ h => h.exists_above

theorem sum_logs {x : L} (hx : x ≠ 0) :
    (fun z => ∑ i, Real.log ‖A.σ z i x‖) =ᵐ[P.μ] fun z => Real.log ‖arch (Algebra.norm (K n) x) z‖ := by
  filter_upwards [A.above] with z hz
  obtain ⟨φ,a,hφ,ha⟩ := hz
  simp only [← ha,← hφ,← a.norm,norm_prod]
  exact (Real.log_prod (fun i _ => norm_ne_zero_iff.mpr ((map_ne_zero (a.map i)).mpr hx))).symm

theorem product_formula {x : L} (hx : x ≠ 0) :
    ∃ s : Finset (ZPoly n), (∀ p ∉ s, ∀ i, (A.val (some p)).value i x = 1) ∧
      (∫ z, ∑ i, Real.log ‖A.σ z i x‖ ∂P.μ) + P.infinity * (∑ i, Real.log ((A.val none).value i x)) +
        ∑ p ∈ s, P.weight p * (∑ i, Real.log ((A.val (some p)).value i x)) = 0 := by
  classical
  let t := Algebra.norm (K n) x
  have ht : t ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  have hf : {p | ¬∀ i, (A.val (some p)).value i x = 1}.Finite := eventually_unit A.val hx
  let s := (orders t).2.support ∪ hf.toFinset
  refine ⟨s,?_ ,?_⟩
  · intro p hp
    by_contra! hn
    exact hp (Finset.mem_union_right _ (hf.mem_toFinset.mpr (not_forall.mpr hn)))
  rw [integral_congr_ae (A.sum_logs hx)]
  simp only [Lift.log_sum _ hx]
  have he := Finset.sum_subset (f:=fun p => P.weight p * Real.log (atPlace (some p) t))
    (show (orders t).2.support ⊆ s from Finset.subset_union_left)
    (fun p _ hp => by simp only [finitely_supported ht hp,Real.log_one,mul_zero])
  exact he ▸ FunctionField.product_formula P ht

end System

end FieldCover
end
end ZilberPink.Precision.DiskMoments
