import ZilberPink.PolarizedCopies

/-!
# Clearing denominators in a twisted Hodge test

An arbitrary invertible change of complex coordinates acts on the
frame and on a tensor. If the resulting tensor is real up to a
nonzero complex scale, the Hodge test uses only the adjugate of
the untwisted frame. The equations still make sense when its
limiting determinant vanishes.
-/

namespace ZilberPink.Coordinates.Tensor

open Set ComplexGerms Filter

variable {r n m k : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {A T H : Mat r} {u v : Word r m k → ℂ} {c : ℂ}

theorem balanced_iff_adjugate_of_twist (hH : Polarized w a Q H) (ha : A.det ≠ 0) (ht : T.det ≠ 0)
    (hs : ∀ p, step a (T * A) p = step a H p) (hv : star v = v)
    (hc : c ≠ 0) (he : v = c • (rho m k T).mulVec u) :
    Balanced w a H v ↔ ∀ s, weight w a s < 0 → (rho m k A.adjugate).mulVec u s = 0 := by
  have hd : (T * A).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero ht ha
  have hp : (rho m k (T * A)⁻¹).mulVec v = c • (rho m k A⁻¹).mulVec u := by
    rw [he, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← rho_mul, Matrix.mul_inv_rev, mul_assoc,
      T.nonsing_inv_mul (isUnit_iff_ne_zero.mpr ht), mul_one]
  have hq : A.adjugate = (A.det • (1 : Mat r)) * A⁻¹ := by
    rw [← Matrix.adjugate_mul, mul_assoc, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ha), mul_one]
  refine (weight_zero_iff_filtered hH hv hd hs).trans (forall_congr' fun s => forall_congr' fun _ => ?_)
  rw [hp, Pi.smul_apply, smul_eq_mul, hq, rho_mul, ← Matrix.mulVec_mulVec, rho_scalar, Matrix.mulVec_diagonal]
  simp only [mul_eq_zero, hc, pow_ne_zero _ ha, false_or]

variable {F : Vec n → Mat r} {g : Vec n → Word r m k → ℂ} {b : Vec n}

private theorem analytic_adjugate (hF : ∀ i j, AnalyticAt ℂ (fun z => F z i j) b) (i j : Fin r) :
    AnalyticAt ℂ (fun z => (F z).adjugate i j) b := by
  simp_rw [Matrix.adjugate_apply,Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro p _
  simp_rw [Matrix.updateRow_apply]
  split
  · exact analyticAt_const
  · exact hF _ _

theorem zerosAt_adjugate_test (hF : ∀ i j, AnalyticAt ℂ (fun z => F z i j) b)
    (hg : ∀ s, AnalyticAt ℂ (fun z => g z s) b) :
    ZerosAt {z | ∀ s, weight w a s < 0 → (rho m k (F z).adjugate).mulVec (g z) s = 0} b := by
  classical
  let f := fun s z => (rho m k (F z).adjugate).mulVec (g z) s
  let I := Finset.univ.filter (fun s : Word r m k => weight w a s < 0)
  refine ⟨I.image f, ?_, Eventually.of_forall fun _ => ?_⟩
  · intro p hp
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hp
    change AnalyticAt ℂ (fun z => ∑ t, rho m k (F z).adjugate s t * g z t) b
    exact Finset.analyticAt_fun_sum _ fun t _ => (rho_analyticAt m k (analytic_adjugate hF) s t).mul (hg t)
  simp only [mem_setOf_eq,Finset.forall_mem_image,f,I,Finset.mem_filter,Finset.mem_univ,true_and]

end ZilberPink.Coordinates.Tensor
