import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Free-module coordinates modulo one monic equation

Taking remainders gives an additive surjection with principal kernel.
The expansion of a scalar remainder explains the number of shifted
copies of a generator needed over the smaller polynomial ring.
-/

namespace ZilberPink.Separation.Nilpotence

noncomputable section

open Polynomial

variable {R B ι : Type} [CommRing R] [CommRing B]
variable (e : R ≃+* Polynomial B) (Q : Polynomial B)

def reduce : (ι → R) →+ ((ι × Fin Q.natDegree) → B) where
  toFun x j := (e (x j.1) %ₘ Q).coeff j.2
  map_zero' := by funext j; simp
  map_add' := by
    intro x y
    funext j
    simp only [Pi.add_apply, map_add, add_modByMonic, coeff_add]

lemma reduce_smul (b : B) (x : ι → R) :
    reduce e Q (e.symm (C b) • x) = b • reduce e Q x := by
  funext j
  change (e (e.symm (C b) * x j.1) %ₘ Q).coeff j.2 =
    b * (e (x j.1) %ₘ Q).coeff j.2
  rw [map_mul, RingEquiv.apply_symm_apply, C_mul', smul_modByMonic, coeff_smul, smul_eq_mul]

variable [Nontrivial B] {Q}

private lemma remainder_mem (hm : Q.Monic) (p : Polynomial B) :
    p %ₘ Q ∈ degreeLT B Q.natDegree := by
  rw [mem_degreeLT, ← degree_eq_natDegree hm.ne_zero]
  exact degree_modByMonic_lt _ hm

lemma reduce_surjective (hm : Q.Monic) : Function.Surjective (reduce (ι := ι) e Q) := by
  intro y
  let f := degreeLTEquiv B Q.natDegree
  let z (i : ι) := f.symm (fun j => y (i,j))
  refine ⟨fun i => e.symm (z i).val, ?_⟩
  funext ⟨i,j⟩
  have hd := mem_degreeLT.mp (z i).property
  rw [← degree_eq_natDegree hm.ne_zero] at hd
  change (e (e.symm (z i).val) %ₘ Q).coeff j = y (i,j)
  rw [RingEquiv.apply_symm_apply, (modByMonic_eq_self_iff hm).mpr hd]
  exact congrFun (f.apply_symm_apply (fun j => y (i,j))) j

lemma reduce_zero_iff (hm : Q.Monic) (x : ι → R) :
    reduce e Q x = 0 ↔ ∃ w : ι → R, x = e.symm Q • w := by
  constructor
  · intro hx
    have hd (i : ι) : Q ∣ e (x i) := by
      apply (modByMonic_eq_zero_iff_dvd hm).mp
      apply (degreeLTEquiv_eq_zero_iff_eq_zero (remainder_mem hm (e (x i)))).mp
      funext j
      exact congrFun hx (i,j)
    choose w hw using hd
    refine ⟨fun i => e.symm (w i), ?_⟩
    funext i
    apply e.injective
    simpa only [Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply] using hw i
  · rintro ⟨w, rfl⟩
    funext j
    change (e (e.symm Q * w j.1) %ₘ Q).coeff j.2 = 0
    rw [map_mul, RingEquiv.apply_symm_apply,
      (modByMonic_eq_zero_iff_dvd hm).mpr (dvd_mul_right _ _), coeff_zero]

lemma reduce_eq_iff (hm : Q.Monic) (x y : ι → R) :
    reduce e Q x = reduce e Q y ↔ ∃ w : ι → R, x - y = e.symm Q • w := by
  rw [← reduce_zero_iff e hm, map_sub, sub_eq_zero]

lemma reduce_mul (hm : Q.Monic) (a : R) (x : ι → R) :
    reduce e Q (a • x) = ∑ j : Fin Q.natDegree,
      (e a %ₘ Q).coeff j • reduce e Q (e.symm (X ^ (j : ℕ)) • x) := by
  have he : reduce e Q (a • x) = reduce e Q (e.symm (e a %ₘ Q) • x) := by
    apply (reduce_eq_iff e hm _ _).mpr
    refine ⟨e.symm (e a /ₘ Q) • x, ?_⟩
    rw [← sub_smul, smul_smul, ← map_mul, modByMonic_eq_sub_mul_div,
      map_sub, RingEquiv.symm_apply_apply, sub_sub_cancel]
  have hh : e a %ₘ Q = ∑ j : Fin Q.natDegree, C ((e a %ₘ Q).coeff j) * X ^ (j : ℕ) := by
    simp only [C_mul_X_pow_eq_monomial]
    exact congrArg Subtype.val ((degreeLTEquiv B Q.natDegree).symm_apply_apply
      ⟨_, remainder_mem hm (e a)⟩).symm
  rw [he]
  conv_lhs => rw [hh, map_sum, Finset.sum_smul, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, mul_smul, reduce_smul]

end

end ZilberPink.Separation.Nilpotence
