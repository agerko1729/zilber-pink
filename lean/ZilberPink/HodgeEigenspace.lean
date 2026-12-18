import ZilberPink.HodgeBases
import ZilberPink.LieInclusion
import ZilberPink.LinearDetector
import ZilberPink.RealLieArc

/-!
# Hodge vectors and infinitesimal eigenvectors

For a fixed total weight all integral Hodge vectors share the
same infinitesimal character. Conversely, a common integral
eigenvector for generators of the point Lie algebra is balanced.
-/

namespace ZilberPink.Coordinates.Tensor

open Set

variable {r m k : ℕ} {w p : ℤ} {a : Fin r → ℤ} {B : Mat r}
  {Q : Matrix (Fin r) (Fin r) ℚ}

/-- Differentiate the common scalar condition along a flow.
One nonzero coordinate determines the scalar on the entire space. -/
theorem common_eigenvalue_of_hodgeVectors (hB : B.det ≠ 0)
    {v : Word r m k → ℂ} (hv : v ∈ hodgeVectors w a B m k p) (hn : v ≠ 0)
    {X : Mat r} (hX : X ∈ lieSpace (rational_pointGroup w a B hB))
    {A : Matrix (Word r m k) (Word r m k) ℂ}
    (hd : ∀ u i, HasDerivAt (fun t => (rho m k (expFlow X t)).mulVec u i) (A.mulVec u i) 0) :
    ∃ c : ℂ, ∀ u ∈ hodgeVectors w a B m k p, A.mulVec u = c • u := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! hz
    exact hn (funext hz)
  refine ⟨A.mulVec v j / v j, fun u hu => ?_⟩
  have hb : ∀ i, ![v, u] i ∈ hodgeVectors w a B m k p := by
    intro i
    fin_cases i
    · exact hv
    · exact hu
  funext s
  have he : (fun t => (rho m k (expFlow X t)).mulVec u s * v j) =
      (fun t => (rho m k (expFlow X t)).mulVec v j * u s) := by
    funext t
    obtain ⟨c, _, hc⟩ := common_scalar_of_hodgeVectors hB hb _
      ((rational_pointGroup w a B hB).expFlow_mem hX t)
    have h₁ : (rho m k (expFlow X t)).mulVec v = c • v := hc 0
    have h₂ : (rho m k (expFlow X t)).mulVec u = c • u := hc 1
    rw [h₁, h₂]
    exact mul_right_comm _ _ _
  have hh := (hd u s).mul_const (v j)
  rw [he] at hh
  change _ = A.mulVec v j / v j * u s
  rw [div_mul_eq_mul_div, ← hh.unique ((hd v j).mul_const (u s)), mul_div_cancel_right₀ _ hj]

/-- A joint eigenvector with integral coordinates has a rational
line stabilizer. Lie containment then forces the Hodge torus
to preserve its line. -/
theorem balanced_of_lie_span (hB : Polarized w a Q B) {I : Type} (T : I → Mat r)
    (hs : lieSpace (rational_pointGroup w a B hB.basis) ≤ Submodule.span ℂ (range T))
    {u : Word r m k → ℂ} (hi : IntegralVec u)
    (hu : ∀ i, ∃ c : ℂ, ∀ j, HasDerivAt
      (fun t => (rho m k (expFlow (T i) t)).mulVec u j) (c * u j) 0) :
    Balanced w a B u := by
  by_cases hn : u = 0
  · simp [hn, Balanced]
  let G := {S : Mat r | S.det ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ (rho m k S).mulVec u = c • u}
  have hG : RationalGroup G := by
    simpa only [forall_const] using rational_common_scalar (fun _ : Fin 1 => u) (fun _ => hi)
  let D : LineDetector G := ⟨m, k, u, hi, hn, fun _ => Iff.rfl⟩
  have hl : Submodule.span ℂ (range T) ≤ lieSpace hG := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (D.mem_lieSpace_iff hG _).mpr (hu i)
  exact D.balanced_of_torus hB ((torus_le_pointGroup w a B).trans
    (hG.pointGroup_subset_of_lie hB.basis (hs.trans hl)))

end ZilberPink.Coordinates.Tensor
