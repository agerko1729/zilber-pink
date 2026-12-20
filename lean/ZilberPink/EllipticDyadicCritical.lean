import ZilberPink.GaloisFunctionField
import ZilberPink.EllipticMotionCritical
import ZilberPink.LieDescentScalar

/-! The critical points and exceptional fibers of an arithmetic rational coordinate are finite and algebraic. -/

namespace ZilberPink.EllipticDyadic

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover Fuchsian
variable {P : Finset ℂ}

structure Chart (P : Finset ℂ) where
  sites : ∀ t ∈ P, IsAlgebraic ℚ t
  J : PlaneFunction P ∅
  algebraic : J.Algebraic
  ordinary : ∃ x ∉ P, deriv J.val x ≠ 0

namespace Chart

variable (C : Chart P)

theorem commute (σ : ArithmeticAut) (t : ℂ) : C.J.val (σ t) = σ (C.J.val t) := by
  have he (p : Polynomial ℂ) (h : ∀ i, IsAlgebraic ℚ (p.coeff i)) :
      p.eval (σ t) = σ (p.eval t) := by
    simp only [Polynomial.eval_eq_sum_range,map_sum,map_mul,map_pow]
    exact Finset.sum_congr rfl fun i _ => by rw [σ.fix (h i)]
  rw [PlaneFunction.val,PlaneFunction.val,map_div₀,he _ C.algebraic.1,he _ C.algebraic.2]

theorem arithmetic_value {t : ℂ} (ht : IsAlgebraic ℚ t) : IsAlgebraic ℚ (C.J.val t) := by
  apply algebraic_of_finite_orbit
  refine (finite_singleton (C.J.val t)).subset ?_
  rintro _ ⟨σ,rfl⟩
  change σ (C.J.val t) = C.J.val t
  rw [←C.commute,σ.fix ht]

def bad := {t : ℂ | t ∉ P ∧ deriv C.J.val t = 0}

theorem finite_bad : C.bad.Finite := by
  obtain ⟨x,hx,hd⟩ := C.ordinary
  obtain ⟨Q,_,_,_,hq⟩ := EllipticMotion.delete_critical hx (C.J.nonzero x hx) hd
  exact Q.finite_toSet.subset fun t ht => by by_contra hn;exact hq t hn ht.2

theorem algebraic_bad {t : ℂ} (ht : t ∈ C.bad) : IsAlgebraic ℚ t := by
  apply algebraic_of_finite_orbit
  refine C.finite_bad.subset ?_
  rintro _ ⟨σ,rfl⟩
  have h := conjugate_derivative C.sites σ (f:=C.J.val) (fun _ _ => rfl) ht.1
    (C.J.nonzero t ht.1) (C.J.analytic ht.1).differentiableAt.hasDerivAt
  have he : (fun z => σ (C.J.val (σ.symm z))) = C.J.val := by
    funext z;rw [←C.commute,σ.apply_symm_apply]
  rw [he,ht.2,map_zero] at h
  exact ⟨off_arithmetic C.sites σ ht.1,h.deriv⟩

def level (u : ℂ) := {t : ℂ | t ∉ P ∧ C.J.val t = u}

theorem finite_level (u : ℂ) : (C.level u).Finite := by
  let p := C.J.a - Polynomial.C u * C.J.b
  have he (t) (ht : t ∉ P) : p.eval t = 0 ↔ C.J.val t = u := by
    simp only [p,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,sub_eq_zero,
      PlaneFunction.val,div_eq_iff (C.J.nonzero t ht)]
  have hp : p ≠ 0 := by
    intro h
    obtain ⟨x,hx,hd⟩ := C.ordinary
    have hv : C.J.val =ᶠ[𝓝 x] fun _ => u := by
      filter_upwards [(isOpen_punctured P).eventually_mem hx] with t ht
      exact (he t ht).mp (by rw [h,Polynomial.eval_zero])
    exact hd (hv.deriv_eq.trans (deriv_const ..))
  exact p.roots.toFinset.finite_toSet.subset fun t ht =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr ((he t ht.1).mpr ht.2))

theorem algebraic_level {t u : ℂ} (hu : IsAlgebraic ℚ u) (ht : t ∈ C.level u) : IsAlgebraic ℚ t := by
  apply algebraic_of_finite_orbit
  refine (C.finite_level u).subset ?_
  rintro _ ⟨σ,rfl⟩
  exact ⟨off_arithmetic C.sites σ ht.1,(C.commute σ t).trans ((congrArg σ ht.2).trans (σ.fix hu))⟩

end Chart

end
end ZilberPink.EllipticDyadic
