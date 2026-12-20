import ZilberPink.ConjugateBelyiPolynomial
import ZilberPink.ConjugateTannakaDescent
import ZilberPink.BelyiModel

/-!
# Pullback of an arithmetic connection by an algebraic polynomial
-/

namespace ZilberPink.Fuchsian

open Matrix Coordinates Filter Set BoundaryFamily PathCover AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P Q : Finset ℂ} {f : Space P → Space Q} (hf : (model P).RegularInCharts (model Q) f)
    {r : ℕ} {A : ℂ → Mat r} {V : Variation (model Q) r}

def Realization.pullLine (C : Realization V A) {g : ℂ → ℂ} (hg : ∀ x, g (coord x) = coord (f x))
    (ha : ∀ t ∉ P, DifferentiableAt ℂ g t) : Realization (V.pullback hf) (pull g A) where
  C x := C.C (f x) ∘ g
  det x := by rw [Function.comp_apply,hg];exact C.det _
  equation x := by
    have he := C.equation (f x)
    rw [← hg] at he
    exact (he.scomp _ (ha _ (coord_notMem x)).hasDerivAt).congr_deriv (smul_mul_assoc _ _ _).symm
  overlap x := by
    refine (hf.preimage_near (C.overlap (f x))).mono fun y h hy => ?_
    rw [Function.comp_apply,Function.comp_apply,hg]
    exact h hy

private theorem eval_fixed (σ : ArithmeticAut) {q : Polynomial ℂ} (h : q.map σ.toRingHom = q) (t : ℂ) :
    q.eval (σ t) = σ (q.eval t) := by
  calc
    _ = (q.map σ.toRingHom).eval (σ t) := by rw [h]
    _ = _ := Polynomial.eval_map_apply σ.toRingHom t

theorem conjugate_polynomial_pull (σ : ArithmeticAut) (A : ℂ → Mat r) {q : Polynomial ℂ}
    (h : q.map σ.toRingHom = q) : conjugate σ (pull q.eval A) = pull q.eval (conjugate σ A) := by
  have hd : q.derivative.map σ.toRingHom = q.derivative := by rw [← Polynomial.derivative_map,h]
  funext z
  obtain ⟨u,rfl⟩ := σ.surjective z
  rw [conjugate_apply,pull,pull,eval_fixed σ h,conjugate_apply,(q.hasDerivAt _).deriv,(q.hasDerivAt _).deriv,eval_fixed σ hd]
  exact Matrix.ext fun i j => map_mul σ _ _

variable (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hq : ∀ t ∈ Q, IsAlgebraic ℚ t)

include hp hq in
theorem ArithmeticConnection.polynomial_pull (h : ArithmeticConnection V) {q : Polynomial ℂ}
    (hd : 0 < q.natDegree) (ha : ∀ n, IsAlgebraic ℚ (q.coeff n))
    (he : ∀ x, q.eval (coord x) = coord (f x)) : ArithmeticConnection (V.pullback hf) := by
  obtain ⟨A,ha',hl,⟨C⟩⟩ := h
  let D := C.pullLine hf he (fun t _ => (q.hasDerivAt t).differentiableAt)
  have ht := hl.polynomial_pull (P:=P) (fun _ hu => C.analytic_connection hu) hd
  refine ⟨_,(D.regular_of_logarithmicEnds ht).arithmetic hp ?_,ht,⟨D⟩⟩
  intro σ t hv
  have hk : q.map σ.toRingHom = q := by ext n;rw [Polynomial.coeff_map];exact σ.fix (ha n)
  have hy : q.eval t ∉ Q := by rw [show q.eval t = _ from he (of t hv)];exact coord_notMem _
  rw [← conjugate_apply,conjugate_polynomial_pull σ _ hk,pull,pull,eval_fixed σ hk,conjugate_apply,ha'.equivariant hq σ _ hy]

include hp hq in
theorem ArithmeticConnection.cover_pull (h : ArithmeticConnection V) (C : PolynomialCover P Q) :
    ArithmeticConnection (V.pullback C.regular) := by
  apply h.polynomial_pull C.regular hp hq (q:=Belyi.lifted C.poly)
    (by simpa [Belyi.lifted] using C.pass.1) _ (fun x => Belyi.lifted_eval _ _)
  intro n
  rw [Belyi.lifted,Polynomial.coeff_map]
  exact isAlgebraic_algebraMap _

end
end ZilberPink.Fuchsian
