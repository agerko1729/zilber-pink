import ZilberPink.LineApproxAbsolute
import ZilberPink.LineApproxProduct
import Mathlib.FieldTheory.SplittingField.Construction

/-!
# Degree times absolute height of a polynomial root

Roots of an irreducible polynomial have the same
absolute height. In a splitting field we bound the
product of their multiplicative heights using the
finite and infinite places separately.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    {f : Polynomial ℤ}

private abbrev ratPoly (f : Polynomial ℤ) := f.map (algebraMap ℤ ℚ)

private theorem ratPoly_map : (ratPoly f).map (algebraMap ℚ K) = f.map (Int.castRingHom K) := by
  rw [ratPoly,Polynomial.map_map,Subsingleton.elim ((algebraMap ℚ K).comp (algebraMap ℤ ℚ)) (Int.castRingHom K)]

theorem absoluteHeight_eq {x : K} {y : F} (hf : Irreducible f) (hd : f.natDegree ≠ 0)
    (hx : (f.map (Int.castRingHom K)).eval x = 0) (hy : (f.map (Int.castRingHom F)).eval y = 0) :
    absoluteHeight x = absoluteHeight y := by
  letI : Fact (Irreducible (ratPoly f)) := ⟨(hf.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map.mp hf⟩
  rw [← ratPoly_map,eval_map] at hx hy
  have h := absoluteHeight_map (AdjoinRoot.lift (algebraMap ℚ K) x hx) (AdjoinRoot.root (ratPoly f))
  have h' := absoluteHeight_map (AdjoinRoot.lift (algebraMap ℚ F) y hy) (AdjoinRoot.root (ratPoly f))
  rw [AdjoinRoot.lift_root] at h h'
  exact h.trans h'.symm

private theorem height_of_splits (hf : Irreducible f) (hd : f.natDegree ≠ 0)
    (hs : (f.map (Int.castRingHom K)).Splits) {y : F} (hy : (f.map (Int.castRingHom F)).eval y = 0) :
    f.natDegree * absoluteHeight y ≤ (poly f).logMahlerMeasure := by
  classical
  let p := f.map (Int.castRingHom K)
  have hn : p ≠ 0 := Polynomial.map_ne_zero_iff (Int.castRingHom K).injective_int |>.mpr hf.ne_zero
  have hi : Irreducible (ratPoly f) := (hf.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map.mp hf
  have hp : p.Separable := by unfold p; rw [← ratPoly_map]; exact hi.separable.map
  let s : Finset K := ⟨p.roots,nodup_roots hp⟩
  have hc : s.card = f.natDegree := hs.natDegree_eq_card_roots.symm.trans
    (natDegree_map_eq_of_injective (Int.castRingHom K).injective_int f)
  have he : p = C (f.leadingCoeff:K) * ∏ x ∈ s, (X-C x) := by
    have he := hs.eq_prod_roots
    rw [leadingCoeff_map_of_injective (Int.castRingHom K).injective_int] at he
    exact he
  have h := Real.log_le_log (Finset.prod_pos fun x _ => Height.mulHeight₁_pos x) (height_product he hf.ne_zero)
  rw [Real.log_prod (fun x _ => (Height.mulHeight₁_pos x).ne'),Real.log_pow,← logMahlerMeasure_eq_log_MahlerMeasure] at h
  have hv : (0:ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hh (x : K) (hx : x ∈ s) : Real.log (Height.mulHeight₁ x) = absoluteHeight y * Module.finrank ℚ K := by
    have ht := absoluteHeight_eq hf hd ((mem_roots hn).mp hx) hy
    exact (div_eq_iff hv.ne').mp ht
  rw [Finset.sum_congr rfl hh,Finset.sum_const,nsmul_eq_mul,hc] at h
  exact (mul_le_mul_iff_left₀ hv).mp (by linarith only [h])

theorem absoluteHeight_le_mahler {y : F} (hf : Irreducible f) (hd : f.natDegree ≠ 0)
    (hy : (f.map (Int.castRingHom F)).eval y = 0) :
    f.natDegree * absoluteHeight y ≤ (poly f).logMahlerMeasure := by
  let K := (ratPoly f).SplittingField
  letI : NumberField K := NumberField.of_module_finite ℚ K
  have hs : (f.map (Int.castRingHom K)).Splits := by
    rw [← ratPoly_map]
    exact SplittingField.splits _
  exact height_of_splits hf hd hs hy

end
end ZilberPink.Precision.LineApprox
