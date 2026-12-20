import ZilberPink.EllipticMotionRatio

/-!
# Deleting the poles and critical points of a nonconstant rational coordinate
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Infinitesimal Matrix PathCover DiskFlow LogDegree OrbitDescent.Jet PlaneVariation FilteredLine.LineJet
namespace EllipticMotion
variable {x u : ℂ} {P : Finset ℂ} {σ : ArithmeticAut}

theorem analytic_ratio {p q : Polynomial ℂ} (h : q.eval x ≠ 0) : AnalyticAt ℂ (ratio p q) x :=
  (analyticAt_id.aeval_polynomial p).div (analyticAt_id.aeval_polynomial q) h

theorem derivative_ratio {p q : Polynomial ℂ} (h : q.eval x ≠ 0) :
    deriv (ratio p q) x = (p.derivative*q - p*q.derivative).eval x / (q.eval x)^2 := by
  simp only [Polynomial.eval_sub,Polynomial.eval_mul]
  exact ((p.hasDerivAt x).div (q.hasDerivAt x) h).deriv

theorem delete_critical {p q : Polynomial ℂ} (hx : x ∉ P) (hq : q.eval x ≠ 0) (hd : deriv (ratio p q) x ≠ 0) :
    ∃ Q : Finset ℂ, P ⊆ Q ∧ x ∉ Q ∧ AnalyticOnNhd ℂ (ratio p q) (punctured Q) ∧
      ∀ z ∉ Q, deriv (ratio p q) z ≠ 0 := by
  let D := p.derivative*q - p*q.derivative
  have hD : D.eval x ≠ 0 := by
    rw [derivative_ratio hq] at hd
    exact (div_ne_zero_iff.mp hd).1
  let T := q*D
  have ht : T.eval x ≠ 0 := by rw [show T = q*D from rfl,Polynomial.eval_mul];exact mul_ne_zero hq hD
  have hn : T ≠ 0 := by intro he;rw [he,Polynomial.eval_zero] at ht;exact ht rfl
  let Q := P ∪ T.roots.toFinset
  have he (z) : z ∈ Q ↔ z ∈ P ∨ T.eval z = 0 := by
    simp only [Q,Finset.mem_union,Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot]
  have hv (z) (hz : z ∉ Q) : q.eval z ≠ 0 ∧ D.eval z ≠ 0 := by
    have h : T.eval z ≠ 0 := fun h => hz ((he z).mpr (.inr h))
    rw [show T = q*D from rfl,Polynomial.eval_mul] at h
    exact mul_ne_zero_iff.mp h
  refine ⟨Q,Finset.subset_union_left,fun h => ((he _).mp h).elim hx ht,fun z hz => analytic_ratio (hv z hz).1,fun z hz => ?_⟩
  obtain ⟨ha,hb⟩ := hv z hz
  rw [derivative_ratio ha]
  exact div_ne_zero hb (pow_ne_zero _ ha)
end EllipticMotion
end
end ZilberPink.Fuchsian
