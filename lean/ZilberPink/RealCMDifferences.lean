import ZilberPink.RealCMTop

/-!
# Even powers of elliptic coordinate differences, with lower terms
-/

namespace ZilberPink.Legendre.RealCM

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Factors ModelObj TriangleCusp AffineLine
variable {k : ℕ} {Y : Subvariety (power k).X}

open MvPolynomial
variable {n : ℕ} (b : Fin k) (r : Fin k → ℚ) (hr : ∀ i j, r i = 0 → r j = 0 → i = j)
    {q : Poly k} (hq : q.totalDegree < 2*n)
include hr hq

theorem linked_differences : LinkedDirections {evenDifferences n b r + q} := by
  apply linked_add_lower (homogeneous_differences _ _ _) hq
  intro σ v j hv hj he
  rw [map_differences] at he
  have hh := zero_differences n b r hv he
  have hb : v b ≠ 0 := by intro h;exact hj ((hh j).trans (by rw [h,mul_zero]))
  have ha : AlgebraicRay v := by
    refine ⟨(v b)⁻¹,inv_ne_zero hb,fun i => ?_⟩
    have he : (v b)⁻¹*v i = (r i:ℂ) := by rw [hh i,mul_left_comm,inv_mul_cancel₀ hb,mul_one]
    rw [he]
    exact isAlgebraic_algebraMap (r i)
  have hz (i : Fin k) (hi : v i = 0) : r i = 0 := by
    exact_mod_cast (mul_eq_zero.mp ((hh i).symm.trans hi)).resolve_right hb
  exact ha.linked j (fun i l hi hl => hr _ _ (hz i hi) (hz l hl))

/-- Arbitrary complex terms of degree less than twice the exponent
are allowed. The source defect bound is automatic for hypersurfaces. -/
theorem finite_optima_differences (hd : (joint k).V.data.e Y ≤ 1)
    (hi : ∀ x ∈ (Y : Set (power k).X), let v := js (origin.slot line k) x
      (∑ i, (v i - (r i:ℂ)*v b)^(2*n)) + eval v q = 0) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite := by
  refine finite_optima_of_slopes hd ?_ (linked_differences b r hr hq)
  rintro x hx _ rfl
  simpa only [evenDifferences,map_add,map_sum,map_pow,map_sub,map_mul,eval_X,eval_C] using hi x hx
end
end ZilberPink.Legendre.RealCM
