import ZilberPink.CurveCoverProjection

/-!
# Avoiding an arbitrary finite set after choosing a cover

The exceptional parameters need not be
given by equations of bounded size.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

open Separation Filter

theorem ConjugateSet.avoid_finite (E : CoeffField) {P : ℂ → Prop} (h : ∀ᶠ z in cofinite, P z) :
    ∃ B : ℕ, ∀ {m k S}, ConjugateSet E m k S → B ≤ k → ∀ z ∈ S, P z := by
  classical
  have hh : {z | ¬ P z}.Finite := h
  let D := hh.toFinset
  refine ⟨D.sup (fun z => (minpoly E z).natDegree)+1,fun hS hb z hz => ?_⟩
  by_contra he
  have hm : z ∈ D := hh.mem_toFinset.mpr he
  have hd := (Nat.lt_succ_of_le (Finset.le_sup (f:=fun z => (minpoly E z).natDegree) hm)).trans_le hb
  obtain ⟨J,hJ,_,hz',_⟩ := hS.field z hz
  letI := hJ
  have hi : IsIntegral ℚ z := IsIntegral.map J.val (Algebra.IsIntegral.isIntegral (⟨z,hz'⟩:J))
  have hi' : IsIntegral E z := hi.tower_top
  apply Curve.avoids hS hz (minpoly.ne_zero hi') hd
  rw [view,eval_map]
  exact minpoly.aeval E z

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
