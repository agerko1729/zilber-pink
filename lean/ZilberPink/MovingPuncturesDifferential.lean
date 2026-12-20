import ZilberPink.PlaneConjugateEnds

/-!
# Differentiating conjugated regular functions when the deleted points move
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A B F : ℂ → Mat r}

theorem conjugate_derivative_moving (σ : ArithmeticAut)
    {f : ℂ → ℂ} {a b : Polynomial ℂ} (he : ∀ t ∉ P, f t = a.eval t / b.eval t)
    {x v : ℂ} (hx : x ∉ P) (hb : b.eval x ≠ 0) (hf : HasDerivAt f v x) :
    HasDerivAt (fun z => σ (f (σ.symm z))) (σ v) (σ x) := by
  let g := fun t => a.eval t / b.eval t
  have hg : g =ᶠ[𝓝 x] f := by
    filter_upwards [P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx] with t ht
    exact (he t ht).symm
  have hd := conjugate_derivative (P:=∅) (by simp) σ (a:=a) (b:=b) (f:=g) (fun _ _ => rfl)
    (by simp) hb (hf.congr_of_eventuallyEq hg)
  apply hd.congr_of_eventuallyEq
  have hσ : σ x ∉ P.image σ := fun h => by
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp h
    exact hx (σ.injective he ▸ hu)
  filter_upwards [(P.image σ).finite_toSet.isClosed.isOpen_compl.mem_nhds hσ] with t ht
  exact congrArg σ (he _ (fun h => ht (Finset.mem_image.mpr ⟨_,h,σ.apply_symm_apply t⟩)))

theorem Regular.conjugate_deriv_moving (h : Regular P F)
    (σ : ArithmeticAut) {z : ℂ} {M : Mat r} (hz : z ∉ P) (hd : HasDerivAt F M z) :
    HasDerivAt (conjugate σ F) (σ.toRingHom.mapMatrix M) (σ z) := by
  obtain ⟨N,q,hq⟩ := h
  let b := polePolynomial P ^ N
  have he (x : ℂ) : b.eval x = poles P x ^ N := by simp only [b,Polynomial.eval_pow,eval_polePolynomial]
  have hb : b.eval z ≠ 0 := by rw [he]; exact pow_ne_zero _ ((poles_ne_zero P z).mpr hz)
  let L : (Fin r × Fin r → ℂ) →ₗ[ℂ] Mat r :=
    { toFun := fun v i j => v (i,j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hh : HasDerivAt (fun t (ij : Fin r × Fin r) => conjugate σ F t ij.1 ij.2)
      (fun ij => σ (M ij.1 ij.2)) (σ z) := by
    apply hasDerivAt_pi.mpr
    rintro ⟨i,j⟩
    let e : Mat r →ₗ[ℂ] ℂ := Matrix.entryLinearMap ℂ ℂ i j
    have ha (t) (ht : t ∉ P) : F t i j = (q i j).eval t / b.eval t := by rw [he,hq t ht]
    exact conjugate_derivative_moving σ (f := fun t => F t i j) ha hz hb
      (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z hd)
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hh

theorem Horizontal.conjugate_moving (hf : Horizontal P A B F) (hr : Regular P F) (σ : ArithmeticAut)
    {Q : Finset ℂ} (hQ : P.image σ ⊆ Q) :
    Horizontal Q (conjugate σ A) (conjugate σ B) (conjugate σ F) := by
  intro t ht
  obtain ⟨z,rfl⟩ := σ.surjective t
  have hz : z ∉ P := fun h => ht (hQ (Finset.mem_image_of_mem _ h))
  simp only [conjugate_apply,← map_mul,← map_sub]
  exact hr.conjugate_deriv_moving σ hz (hf z hz)

end
end ZilberPink.Fuchsian
