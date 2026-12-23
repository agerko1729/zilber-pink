import ZilberPink.RealCMRays

/-!
# Even powers of elliptic coordinate differences, with lower terms
-/

/-!
## The slope test with arbitrary lower coefficients
-/

namespace ZilberPink.Legendre.RealCM

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Factors ModelObj TriangleCusp AffineLine
variable {k : ℕ} {Y : Subvariety (power k).X}

open MvPolynomial

theorem linked_add_lower {p q : Poly k} {m : ℕ} (hp : p.IsHomogeneous m)
    (hq : q.totalDegree < m)
    (h : ∀ (σ : ℂ ≃+* ℂ) (v : Vec k) (j : Fin k), (∀ i, (v i).im = 0) → v j ≠ 0 →
      eval v (p.map σ.toRingHom) = 0 → Linked v j) : LinkedDirections {p + q} := by
  intro σ v j hv hj he
  apply h σ v j hv hj
  have hd : (p+q).totalDegree ≤ m := (totalDegree_add p q).trans (max_le hp.totalDegree_le hq.le)
  have ht : homogeneousComponent m (p+q) = p := by
    rw [map_add,homogeneousComponent_of_mem hp,if_pos rfl,homogeneousComponent_eq_zero _ _ hq,add_zero]
  rcases hd.eq_or_lt with heq | hlt
  · have hh := he _ (mem_singleton _)
    rwa [leading,heq,ht] at hh
  rw [←ht,homogeneousComponent_eq_zero _ _ hlt,map_zero,map_zero]

variable (n : ℕ) (b : Fin k) (r : Fin k → ℚ)

def evenDifferences : Poly k := ∑ i, (MvPolynomial.X i - C (r i:ℂ) * MvPolynomial.X b)^(2*n)

theorem homogeneous_differences : (evenDifferences n b r).IsHomogeneous (2*n) := by
  apply IsHomogeneous.sum
  intro i _
  simpa only [one_mul] using ((isHomogeneous_X ℂ i).sub (isHomogeneous_C_mul_X (r i:ℂ) b)).pow (2*n)

theorem map_differences (σ : ℂ ≃+* ℂ) : (evenDifferences n b r).map σ.toRingHom = evenDifferences n b r := by
  simp only [evenDifferences,map_sum,map_pow,map_sub,map_mul,map_X,map_C,map_ratCast]

theorem zero_differences {v : Vec k} (hv : ∀ i, (v i).im = 0) (he : eval v (evenDifferences n b r) = 0) :
    ∀ i, v i = (r i:ℂ)*v b := by
  let w := fun i => (v i).re - (r i:ℝ)*(v b).re
  have hr (i) : ((v i).re:ℂ) = v i := Complex.ext rfl (hv i).symm
  have hw (i) : (w i:ℂ) = v i - (r i:ℂ)*v b := by unfold w; push_cast; rw [hr,hr]
  have hh : ∑ i, (w i^2)^n = 0 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum,Complex.ofReal_pow,hw,Complex.ofReal_zero,evenDifferences,pow_mul,
      map_sum,map_pow,map_sub,map_mul,eval_X,eval_C] using he
  intro i
  have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => pow_nonneg (sq_nonneg (w i)) n)).mp hh i (Finset.mem_univ _)
  have hz : w i = 0 := by by_contra h;exact pow_ne_zero _ (pow_ne_zero _ h) ht
  exact sub_eq_zero.mp ((hw i).symm.trans (by rw [hz,Complex.ofReal_zero]))
end
end ZilberPink.Legendre.RealCM

/-! ## Even powers of coordinate differences -/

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
