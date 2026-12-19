import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Volume bound from integral spanning vectors in a Hermitian gauge

Hadamard's inequality in an orthonormal basis bounds the
covolume of the lattice, since a nonsingular integral
change of basis has absolute determinant at least one.
-/

namespace ZilberPink.DyadicOrbit

open Module InnerProductSpace
noncomputable section

variable {q : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (o : OrthonormalBasis (Fin q) ℂ E) (b : Basis (Fin q) ℂ E)

theorem volume_bound {M : ℝ} (hb : ∀ i, ‖b i‖ ≤ M) : ‖o.toBasis.det b‖ ≤ M^q := by
  have h := Module.finrank_eq_card_basis b
  let a := gramSchmidtOrthonormalBasis h b
  have ha : ‖o.toBasis.det a.toBasis‖ = 1 := o.det_to_matrix_orthonormalBasis a
  rw [← Basis.det_mul_det o.toBasis a.toBasis b,norm_mul,ha,one_mul,
    show a.toBasis.det b = ∏ i, inner ℂ (a i) (b i) from gramSchmidtOrthonormalBasis_det h b,norm_prod]
  calc
    _ ≤ ∏ _i : Fin q, M := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
      (norm_inner_le_norm _ _).trans (by rw [a.norm_eq_one,one_mul]; exact hb i)
    _ = _ := by simp

omit [FiniteDimensional ℂ E] in
private theorem one_le_volume (a : Basis (Fin q) ℂ E)
    (ha : ∀ i j, ∃ t : ℤ, (t:ℂ) = b.repr (a i) j) : 1 ≤ ‖b.det a‖ := by
  choose z hz using ha
  let A : Matrix (Fin q) (Fin q) ℤ := fun i j => z j i
  have he : b.det a = (A.det : ℂ) := by
    rw [b.det_apply,show b.toMatrix a = (Int.castRingHom ℂ).mapMatrix A from Matrix.ext fun i j => (hz j i).symm,
      ← RingHom.map_det]
    rfl
  have hn : A.det ≠ 0 := by
    intro h
    exact (b.isUnit_det a).ne_zero (by rw [he,h,Int.cast_zero])
  rw [he,Complex.norm_intCast]
  exact_mod_cast (show 1 ≤ |A.det| from abs_pos.mpr hn)

theorem integral_volume_le {I : Type} (v : I → E) (hv : Submodule.span ℂ (Set.range v) = ⊤)
    (hz : ∀ i j, ∃ t : ℤ, (t:ℂ) = b.repr (v i) j) {M : ℝ} (hm : ∀ i, ‖v i‖ ≤ M) :
    ‖o.toBasis.det b‖ ≤ M^q := by
  classical
  let c := Basis.ofSpan hv.ge
  let a := c.reindex (c.indexEquiv b)
  have ha (i : Fin q) : ∃ j, v j = a i := by
    apply Basis.ofSpan_subset hv.ge
    exact ⟨_,(c.reindex_apply _ _).symm⟩
  choose f hf using ha
  have ht := one_le_volume b a (fun i j => by rw [← hf]; exact hz _ j)
  have hh := volume_bound o a (fun i => by rw [← hf]; exact hm _)
  rw [← Basis.det_mul_det o.toBasis b a,norm_mul] at hh
  exact (le_mul_of_one_le_right (norm_nonneg _) ht).trans hh

theorem log_volume_le {I : Type} (v : I → E) (hv : Submodule.span ℂ (Set.range v) = ⊤)
    (hz : ∀ i j, ∃ t : ℤ, (t:ℂ) = b.repr (v i) j) {k D : ℝ} (hk : 1 < k) (hm : ∀ i, ‖v i‖ ≤ k^D) :
    Real.log ‖o.toBasis.det b‖ / Real.log k ≤ D*q := by
  have hh := Real.log_le_log (norm_pos_iff.mpr (o.toBasis.isUnit_det b).ne_zero) (integral_volume_le o b v hv hz hm)
  rw [Real.log_pow,Real.log_rpow (zero_lt_one.trans hk)] at hh
  apply (div_le_iff₀ (Real.log_pos hk)).mpr
  linarith only [hh]

end
end ZilberPink.DyadicOrbit
