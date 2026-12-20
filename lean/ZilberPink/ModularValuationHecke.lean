import ZilberPink.NodeHeckeRelation

/-! At every positive determinant the monic modular polynomial has coefficients polynomial in J over the algebraic integers. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Set Function Filter
open scoped Topology
noncomputable section

open Polynomial Delta
variable {N : ℕ} (hN : 0 < N)

def equation (N : ℕ) (z : ℂ) : Polynomial ℂ := ∏ A : Rep N, (X - C (J (frac A.mat z)))

theorem monic_equation (N : ℕ) (z : ℂ) : (equation N z).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem eval_equation (N : ℕ) (z c : ℂ) : (equation N z).eval c = heckeProduct N c z := by
  simp [equation,heckeProduct,eval_prod]

private def Good (N : ℕ) (f : ℂ → ℂ) : Prop :=
  (∀ z : ℂ, 0 < z.im → AnalyticAt ℂ f z) ∧ Laurent N f

private theorem Good.const {c : ℂ} (h : c ∈ O) : Good N (fun _ => c) :=
  ⟨fun _ _ => analyticAt_const,Laurent.const h⟩

include hN in
private theorem good_coeff (s : Finset (Rep N)) (k : ℕ) :
    Good N (fun z => (∏ A ∈ s, (X - C (J (frac A.mat z)))).coeff k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty,coeff_one]
    split
    · exact Good.const O.one_mem
    exact Good.const O.zero_mem
  | @insert A s ha ih =>
    let p := fun z => ∏ B ∈ s, (X - C (J (frac B.mat z)))
    let a := fun z => J (frac A.mat z)
    have hg : Good N a :=
      ⟨fun z hz => (modular_J.analytic _ (frac_pos (A.det_pos hN) hz)).comp
        (analytic_frac (A.det_pos hN) hz),(Node.repSheet hN A).laurent_J⟩
    have hu : Good N (fun z => (X * p z).coeff k) := by
      cases k with
      | zero => simp only [coeff_X_mul_zero];exact Good.const O.zero_mem
      | succ k => simp only [coeff_X_mul];exact ih k
    simp only [Finset.prod_insert ha,sub_mul,coeff_sub,coeff_C_mul]
    exact ⟨fun z hz => (hu.1 z hz).sub ((hg.1 z hz).mul ((ih k).1 z hz)),
      hu.2.sub (hg.2.mul (ih k).2) hN⟩

include hN in
theorem polynomial_coeff (k : ℕ) :
    ∃ p : Polynomial O, ∀ z : ℂ, 0 < z.im → aeval (J z) p = (equation N z).coeff k := by
  obtain ⟨ha,t,ht⟩ := good_coeff hN Finset.univ k
  have he {z w : ℂ} (h : ∀ c, heckeProduct N c z = heckeProduct N c w) :
      (equation N z).coeff k = (equation N w).coeff k := by
    have e : equation N z = equation N w := Polynomial.funext fun c => by rw [eval_equation,eval_equation,h]
    rw [e]
  have hm : Modular (fun z => (equation N z).coeff k) :=
    ⟨ha,fun z hz => he fun c => (modular_heckeProduct hN c).inv z hz,
      fun z hz => he fun c => (modular_heckeProduct hN c).shift z hz⟩
  obtain ⟨p,_,hp⟩ := (generator hN).polynomial hm ht
  exact ⟨p,hp⟩

end
end ZilberPink.Legendre.ModularValuation
