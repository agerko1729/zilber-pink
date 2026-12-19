import ZilberPink.WeilReturnDepth
import ZilberPink.WeilResidueFinite

/-!
# Counting reduced trace functions through normalized markings

A single loss in precision given by the initial Gram
determinant suffices everywhere in the orbit.
-/

namespace ZilberPink.Trace.Markings

open Function Set ShortWords

variable {W F H D T Γ : Type} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
    [Fintype D] [DecidableEq D] [Fintype H] [Fintype T] (M : Markings W F H D T Γ) (x : M.State)
    (hd : (gram (M.ordinary x) M.w M.b).det ≠ 0)

noncomputable def readings (m : ℕ) : Set (F → ZMod (2^m)) :=
  reduction m '' range (fun g : Γ => coefficient x.full M.e ∘ M.α g⁻¹)

include hd

theorem index_le_readings (n : ℕ) (hf : (M.readings x (n+(gram (M.ordinary x) M.w M.b).det.valuation)).Finite) :
    (M.kernelLevel x n).index ≤ (M.readings x (n+(gram (M.ordinary x) M.w M.b).det.valuation)).ncard := by
  let m := n+(gram (M.ordinary x) M.w M.b).det.valuation
  let J := M.kernelLevel x n
  let f (g : M.kernel) : M.readings x m :=
    ⟨reduction m (coefficient x.full M.e ∘ M.α (g:Γ)⁻¹),_,mem_range_self g.val,rfl⟩
  have h (g k : M.kernel) (he : f g = f k) : (g : M.kernel ⧸ J) = k := by
    rw [QuotientGroup.eq]
    change M.level n ((g⁻¹*k) • x) = M.level n x
    symm
    apply M.level_eq_iff.mpr
    apply tuple_of_tests (M.ordinary_normalized x) (M.ordinary_normalized ((g⁻¹*k) • x)) hd
    intro a _
    change red m (coefficient x.full M.e (M.ι a)) = red m (coefficient ((g⁻¹*k) • x).full M.e (M.ι a))
    have ht := congrArg (fun u : M.readings x m => u.val (M.α g.val (M.ι a))) he
    change red m (coefficient x.full M.e (M.α g.val⁻¹ (M.α g.val (M.ι a)))) =
      red m (coefficient x.full M.e (M.α k.val⁻¹ (M.α g.val (M.ι a)))) at ht
    rw [map_inv,show (M.α g.val)⁻¹ (M.α g.val (M.ι a)) = M.ι a from (M.α g.val).symm_apply_apply _] at ht
    rw [M.coefficient_smul]
    change _ = red m (coefficient x.full M.e (M.α (g.val⁻¹*k.val)⁻¹ (M.ι a)))
    rw [mul_inv_rev,inv_inv,map_mul]
    exact ht
  haveI : Finite (M.readings x m) := hf.to_subtype
  refine Nat.card_le_card_of_injective (fun a : M.kernel ⧸ J => f a.out) ?_
  exact fun a b he => (Quotient.out_eq a).symm.trans ((h a.out b.out he).trans (Quotient.out_eq b))

theorem readings_growth (h : ¬ (range (fun g : Γ => coefficient x.full M.e ∘ M.α g⁻¹)).Finite)
    (hf : ∀ n, (M.readings x n).Finite) : ∃ B : ℕ, ∀ n, 2^n ≤ (M.readings x (B+n)).ncard := by
  have hh := mt (M.finite_orbit_of_fixed x) h
  push Not at hh
  obtain ⟨g,hg⟩ := hh
  obtain ⟨N,hN⟩ := M.index_growth_of_moved x hg
  refine ⟨N + (gram (M.ordinary x) M.w M.b).det.valuation,fun n => ?_⟩
  rw [Nat.add_right_comm]
  exact (hN n).trans (M.index_le_readings x hd _ (hf _))

end ZilberPink.Trace.Markings
