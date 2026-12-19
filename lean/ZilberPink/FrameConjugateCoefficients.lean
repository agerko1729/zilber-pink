import ZilberPink.FrameConjugateSheets
import ZilberPink.FrameConjugateInverse

namespace ZilberPink.FrameConjugate

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover ArithmeticFrame FrameTaylor
variable {P Q : Finset ℂ} {n : ℕ} {M : Model P n} {N : Model Q n} {σ : ℂ ≃+* ℂ}
    (c : M.Conjugate σ N) {f : M.Ω → ℂ}

theorem related_regular (h : M.IsArithmetic) (hf : Regular M f)
    (x : M.Ω) (ha : IsAlgebraic ℚ (M.π x).val) (d : ℕ) :
    Related σ d (along M x f) (along N (c.map x) (scalar c f)) := by
  obtain ⟨p,q,hq,he⟩ := hf x
  let v (p : MvPolynomial (Fin (n+1)) K) := fun z => ev M z p
  have H (p : MvPolynomial (Fin (n+1)) K) (j : ℕ) :
      Related σ j (along M x (v p)) (along N (c.map x) (scalar c (v p))) :=
    related_good c (Good.polynomial (Good.coord h) p) x ha j
  have h₁ : along M x (v q) 0 ≠ 0 := (along_zero ..).trans_ne hq
  have h₂ : along N (c.map x) (scalar c (v q)) 0 ≠ 0 := by
    rw [along_zero,scalar_map]
    exact (map_ne_zero σ).mpr hq
  have hv (y) : scalar c (v p) y = scalar c f y * scalar c (v q) y := by
    rw [← c.map_symm y,scalar_map,scalar_map,scalar_map,← map_mul]
    exact congrArg σ (he _)
  refine ((H p d).mul (inverse (H q) h₁ d)).congr ?_ ?_
  · filter_upwards [(H q d).first.continuousAt.eventually_ne h₁] with t ht
    rw [show along M x (v p) t = along M x f t * along M x (v q) t from he _,mul_inv_cancel_right₀ ht]
  filter_upwards [(H q d).second.continuousAt.eventually_ne h₂] with t ht
  rw [show along N (c.map x) (scalar c (v p)) t = along N (c.map x) (scalar c f) t *
    along N (c.map x) (scalar c (v q)) t from hv _,mul_inv_cancel_right₀ ht]

/-- Conjugation of all Taylor coefficients in the centered base
coordinate. The automorphism may move the algebraic numbers. -/
theorem coeff_regular (h : M.IsArithmetic) (hf : Regular M f)
    (x : M.Ω) (ha : IsAlgebraic ℚ (M.π x).val) (d : ℕ) :
    OrbitDescent.Jet.coeff (along N (c.map x) (scalar c f)) d =
      σ (OrbitDescent.Jet.coeff (along M x f) d) :=
  (related_regular c h hf x ha (d+1)).coeff (Nat.lt_succ_self d)

end
end ZilberPink.FrameConjugate
