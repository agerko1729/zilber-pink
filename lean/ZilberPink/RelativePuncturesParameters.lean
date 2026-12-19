import ZilberPink.RelativePuncturesRotate
import Mathlib.RingTheory.Polynomial.IntegralNormalization

/-!
# Arithmetic parameters with at least one good vertical line
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Coordinates Coordinates.ProjectiveModel PrimeChart.ArithmeticProjection MvPolynomial

noncomputable section

variable {d k : ℕ} {v : Vec (k+1)} {p : Poly (d+(k+1))}

private theorem append_map (σ : ArithmeticAut) (x : Vec d) (w : Vec k) :
    Fin.append (σ ∘ x) (σ ∘ w) = σ ∘ Fin.append x w := by
  funext i
  induction i using Fin.addCases <;> simp

theorem covariant_rotated (hv : v 0 ≠ 0) (ha : ∀ i, IsAlgebraic ℚ (v i)) (hp : Algebraic p) :
    Covariant (rotated v p) := by
  intro σ x
  have he (z : ℂ) : rotate v hv (Fin.cons (σ z) (σ ∘ x)) = σ ∘ rotate v hv (Fin.cons z x) := by
    change Fin.append (σ ∘ HodgeSum.left x) (tilt v hv (Fin.cons (σ z) (σ ∘ HodgeSum.right x))) =
      σ ∘ Fin.append (HodgeSum.left x) (tilt v hv (Fin.cons z (HodgeSum.right x)))
    rw [← append_map]
    congr 1
    funext i
    cases i using Fin.cases <;> simp [tilt,ArithmeticAut.fix σ (ha _)]
  apply Polynomial.funext
  intro t
  obtain ⟨z,rfl⟩ := σ.surjective t
  have hz := Polynomial.eval_map_apply σ.toRingHom (p := (rotated v p).map (eval x)) z
  change _ = ((rotated v p).map (eval x) |>.map σ.toRingHom).eval (σ.toRingHom z)
  rw [hz,Polynomial.eval_map,Polynomial.eval_map,eval_rotated v hv,eval_rotated v hv,he]
  exact eval_arithmetic σ _ hp

variable {g : Polynomial (Poly (d+k))}

theorem Covariant.coefficient (h : Covariant g) (σ : ArithmeticAut) (x : Vec (d+k)) (i : ℕ) :
    eval (σ ∘ x) (g.coeff i) = σ (eval x (g.coeff i)) := by
  have he := congrArg (fun p : Polynomial ℂ => p.coeff i) (h σ x)
  simp only [Polynomial.coeff_map] at he
  exact he

theorem Covariant.normalized (h : Covariant g) : Covariant g.integralNormalization := by
  intro σ x
  ext i
  simp only [Polynomial.coeff_map,Polynomial.integralNormalization_coeff]
  split
  · simp
  change eval (σ ∘ x) (g.coeff i * g.coeff g.natDegree ^ _) =
    σ (eval x (g.coeff i * g.coeff g.natDegree ^ _))
  simp only [map_mul,map_pow,h.coefficient]

private theorem parameter_line (q : Poly (d+k)) (hq : q ≠ 0)
    (ha : ∀ (σ : ArithmeticAut) x, eval (σ ∘ x) q = σ (eval x q)) :
    ∃ h : Poly d, h ≠ 0 ∧ Algebraic h ∧ ∀ x, eval x h ≠ 0 → ∃ w : Vec k, eval (Fin.append x w) q ≠ 0 := by
  let S := {x : Vec d | ∀ w : Vec k, eval (Fin.append x w) q = 0}
  have hi : Invariant S := by
    intro σ x hx w
    rw [show w = σ ∘ (σ.symm ∘ w) from funext fun i => (σ.apply_symm_apply _).symm,append_map,ha,hx,map_zero]
  obtain ⟨y,hy⟩ := (PrimeChart.frequently_eval_ne hq 0).exists
  let w := HodgeSum.right y
  let r : Poly d := aeval (Fin.append X (C ∘ w)) q
  have hr (x : Vec d) : eval x r = eval (Fin.append x w) q := by
    unfold r
    rw [subst_eval]
    have he : (fun i => eval x (Fin.append X (C ∘ w) i)) = Fin.append x w := by
      funext i
      induction i using Fin.addCases <;> simp
    rw [he]
  have hne : eval (HodgeSum.left y) r ≠ 0 := by rwa [hr,show w = HodgeSum.right y from rfl,append_left_right]
  obtain ⟨h,hh,he,hn⟩ := hi.separator (fun x hx => (hr x).trans (hx w)) hne
  refine ⟨h,fun h₀ => hn (by rw [h₀,map_zero]),hh,fun x hx => ?_⟩
  by_contra! hbad
  exact hx (he x hbad)

theorem exists_parameter_equation (hg : g ≠ 0) (ha : Covariant g)
    (hl : ∀ (x : Vec d) (w : Vec k), eval (Fin.append x w) g.leadingCoeff = eval (Fin.append x 0) g.leadingCoeff) :
    ∃ h : Poly d, h ≠ 0 ∧ Algebraic h ∧ ∀ x, eval x h ≠ 0 →
      (∀ w : Vec k, eval (Fin.append x w) g.leadingCoeff ≠ 0) ∧ ∃ w : Vec k, Fin.append x w ∈ good g.integralNormalization := by
  obtain ⟨p,hp,he,hgood⟩ := exists_good_equation _ (Polynomial.monic_integralNormalization hg) ha.normalized
  have hh (σ : ArithmeticAut) (x : Vec (d+k)) :
      eval (σ ∘ x) (p * g.leadingCoeff) = σ (eval x (p * g.leadingCoeff)) := by
    rw [map_mul,map_mul,map_mul,he]
    exact congrArg _ (ha.coefficient σ x g.natDegree)
  obtain ⟨h,hn,hA,hline⟩ := parameter_line _ (mul_ne_zero hp (Polynomial.leadingCoeff_ne_zero.mpr hg)) hh
  refine ⟨h,hn,hA,fun x hx => ?_⟩
  obtain ⟨w,hw⟩ := hline x hx
  rw [map_mul,mul_ne_zero_iff] at hw
  exact ⟨fun t => by rw [hl x t,← hl x w]; exact hw.2, w, hgood _ hw.1⟩

end
end ZilberPink.PathCover.PolynomialOpen
