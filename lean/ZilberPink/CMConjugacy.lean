import ZilberPink.CMIntegral
import ZilberPink.CMMixedCongruence
import ZilberPink.CMClassPrincipal
import ZilberPink.CMGaloisThreshold

/-!
# Conjugacy of singular moduli of the same primitive discriminant
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Delta

open CM

variable {m : ℕ} {z w : ℂ}

theorem integral_points (h : z ∈ Points m) : IsIntegral ℤ (J z) :=
  integral_J (points_upper h) (points_quadratic h)

/-- Congruences at all sufficiently large primes give conjugacy to
the value of the principal form. The intermediate forms need not
be primitive. The initial form must be primitive. -/
theorem conjugate_principal (hz : z ∈ primitivePoints m) :
    ∃ σ : ℂ ≃+* ℂ, σ (J z) = J (principal m) := by
  have hi : ∀ x ∈ J '' Points m, IsIntegral ℤ x := by
    rintro _ ⟨v,hv,rfl⟩
    exact integral_points hv
  obtain ⟨B,hB⟩ := exists_threshold (modular_J.finite_points m) hi
  refine principal_of_prime_steps (P := fun w => ∃ σ : ℂ ≃+* ℂ, σ (J z) = J w)
    hz (max 2 B) ?_ ?_ ⟨RingEquiv.refl _,rfl⟩
  · rintro g v hv ⟨σ,hσ⟩
    exact ⟨σ,hσ.trans (modular_J.frac g (points_upper hv)).symm⟩
  rintro p hp hlarge v hv hw ⟨σ,hσ⟩
  have ho := hp.eq_two_or_odd'.resolve_left (by omega)
  have hd := mixed_divisible hp ho (points_upper hv) (integral_points hv) (integral_points hw)
  obtain ⟨τ,hτ⟩ := hB _ ⟨v,hv,rfl⟩ _ ⟨_,hw,rfl⟩ p hp (by omega) _ hd
  exact ⟨σ.trans τ,(congrArg τ hσ).trans hτ⟩

theorem conjugate_of_primitive (hz : z ∈ primitivePoints m) (hw : w ∈ primitivePoints m) :
    ∃ σ : ℂ ≃+* ℂ, σ (J z) = J w := by
  obtain ⟨σ,hσ⟩ := conjugate_principal hz
  obtain ⟨τ,hτ⟩ := conjugate_principal hw
  exact ⟨σ.trans τ.symm,τ.symm_apply_eq.mpr (hσ.trans hτ.symm)⟩

end Delta
end
end ZilberPink.Legendre
