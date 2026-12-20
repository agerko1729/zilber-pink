import ZilberPink.BraidTwistPlane
import ZilberPink.FrickeSpinArithmetic
import ZilberPink.ConjugateBelyiPull

/-! Descent of the connection in the four-site Legendre example by polynomial pullback. -/

namespace ZilberPink.BraidTwist

open Set Function Matrix Coordinates Module
noncomputable section

open AffineLine PathCover Energy.Characters Legendre Filter unitInterval
open scoped Topology

open Fuchsian

theorem sites_algebraic : ∀ t ∈ sites, IsAlgebraic ℚ t := by
  intro z hz
  simp only [sites,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact isAlgebraic_zero
  · simpa using isAlgebraic_algebraMap (A:=ℂ) (1/2:ℚ)
  · simpa using isAlgebraic_algebraMap (A:=ℂ) (2:ℚ)
  simpa using isAlgebraic_algebraMap (A:=ℂ) (5/2:ℚ)

theorem arithmetic : ArithmeticConnection system := by
  let p : Polynomial ℚ := Polynomial.X * (Polynomial.C (5/2) - Polynomial.X)
  let q := p.map (algebraMap ℚ ℂ)
  have he (z : ℂ) : q.eval z = param z := by simp [q,p,param]
  have hq : 0 < q.natDegree := by
    by_contra hn
    have h' : q.eval 0 = q.eval 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hn)]; simp
    norm_num [he,param] at h'
  have ha (n) : IsAlgebraic ℚ (q.coeff n) := by
    simp only [q,Polynomial.coeff_map]
    exact isAlgebraic_algebraMap (A:=ℂ) _
  have hr := ArithmeticConnection.three_point_le_three usual.variation (by norm_num)
  exact hr.polynomial_pull regular sites_algebraic algebraic_zero_one hq ha (fun x => he _)

end
end ZilberPink.BraidTwist
