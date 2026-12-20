import ZilberPink.EllipticMotionCritical
import ZilberPink.EllipticMotionPartner

/-!
# Ordinary centers and a finite deletion on every conjugated plane
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Infinitesimal Matrix PathCover DiskFlow LogDegree OrbitDescent.Jet PlaneVariation FilteredLine.LineJet
namespace EllipticMotion
variable {x u : ℂ} {P : Finset ℂ} {σ : ArithmeticAut}

variable {A : ℂ → Mat 2} {p q : Polynomial ℂ}
namespace RelativeWitness

variable (H : RelativeWitness A p q x)

include H in
theorem good_sites (hx : x ∉ P) (σ : ArithmeticAut) :
    ∃ Q : Finset ℂ, P.image σ ⊆ Q ∧ σ x ∉ Q ∧ AnalyticOnNhd ℂ (movedRatio σ p q) (punctured Q) ∧
      ∀ z ∉ Q, deriv (movedRatio σ p q) z ≠ 0 := by
  have hy : σ x ∉ P.image σ := by simpa only [Finset.mem_image,σ.injective.eq_iff,exists_eq_right] using hx
  have hq : (q.map σ.toRingHom).eval (σ x) ≠ 0 :=
    (Polynomial.eval_map_apply σ.toRingHom x).symm ▸ (map_ne_zero σ).mpr H.denominator
  have he : (fun t => σ (ratio p q (σ.symm t))) = movedRatio σ p q := by
    funext t;rw [← ratio_map σ,σ.apply_symm_apply];rfl
  have hd := conjugate_derivative_moving σ (f:=ratio p q) (fun _ _ => rfl) hx H.denominator
    (analytic_ratio H.denominator).differentiableAt.hasDerivAt
  rw [he] at hd
  have ht : deriv (movedRatio σ p q) (σ x) ≠ 0 := by rw [hd.deriv];exact (map_ne_zero σ).mpr H.nonsingular
  exact delete_critical hy hq ht

end RelativeWitness
end EllipticMotion
end
end ZilberPink.Fuchsian
