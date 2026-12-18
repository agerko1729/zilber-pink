import ZilberPink.ConjugateGroup
import ZilberPink.IntegralGeneric
import Mathlib.GroupTheory.Commensurable

/-!
# Integral points in two rational markings

Reduction modulo a product of denominators of the change of
basis and its inverse gives a finite test. Two matrices with
the same reduction differ by a group element that is integral
in both markings.
-/

namespace ZilberPink.Coordinates.RationalChange

open FixedSpan

variable {r : ℕ} {H K : Subgroup (RationalChange r)}

private theorem clear_denominator {A : Mat r} (h : ∀ i j, ∃ t : ℚ, (t : ℂ) = A i j) :
    ∃ d : ℤ, d ≠ 0 ∧ Integral ((d : ℂ) • A) := by
  choose q hq using h
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun z : Fin r × Fin r => q z.1 z.2)
  refine ⟨d, nonZeroDivisors.ne_zero d.property, fun i j => ?_⟩
  obtain ⟨k, hk⟩ := hd (i, j)
  have he : (k : ℚ) = (d : ℤ) * q i j := by simpa [zsmul_eq_mul] using hk
  refine ⟨k, ?_⟩
  change (k : ℂ) = ((d : ℤ) : ℂ) * A i j
  rw [← hq]
  exact_mod_cast he

private theorem mul_integral {A B : Mat r} (hA : Integral A) (hB : Integral B) : Integral (A * B) := by
  choose a ha using hA
  choose b hb using hB
  intro i j
  exact ⟨∑ k, a i k * b k j, by simp only [Int.cast_sum, Int.cast_mul, ha, hb, Matrix.mul_apply]⟩

private theorem one_add_integral {A : Mat r} (hA : Integral A) : Integral (1 + A) := by
  intro i j
  obtain ⟨a, ha⟩ := (rational_GL (r := r)).integralPoints.one_mem.1.1 i j
  obtain ⟨b, hb⟩ := hA i j
  exact ⟨a + b, by rw [Int.cast_add, ha, hb, one_l, Matrix.add_apply]⟩

variable (e : RationalChange r)

/-- A finite partition of an integral group such that quotients of
elements in the same part are integral also in the new marking. -/
private theorem exists_finite_test (hH : ∀ t ∈ H, t.integral) :
    ∃ (I : Type) (_ : Finite I) (f : H → I), ∀ t s, f t = f s →
      (e * (t.val⁻¹ * s.val) * e⁻¹).integral := by
  classical
  obtain ⟨m, hm, hl⟩ := clear_denominator e.l_rat
  obtain ⟨n, hn, hv⟩ := clear_denominator e.v_rat
  let N := (m * n).natAbs
  letI : NeZero N := ⟨Int.natAbs_ne_zero.mpr (mul_ne_zero hm hn)⟩
  choose a ha using fun t : H => (hH t.val t.property).1
  let f (t : H) (i j : Fin r) := (a t i j : ZMod N)
  have hleft (t s : H) (he : f t = f s) : Integral (e * (t.val⁻¹ * s.val) * e⁻¹).l := by
    have hdiv (i j : Fin r) : m * n ∣ a s i j - a t i j :=
      Int.natAbs_dvd.mp ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mp (congrFun (congrFun he i) j))
    choose b hb using hdiv
    let B : Mat r := fun i j => (b i j : ℂ)
    have hB : Integral B := fun i j => ⟨b i j, rfl⟩
    have hdiff : s.val.l = t.val.l + ((m : ℂ) * (n : ℂ)) • B := by
      ext i j
      change s.val.l i j = t.val.l i j + (m : ℂ) * (n : ℂ) * (b i j : ℂ)
      rw [← ha, ← ha]
      exact_mod_cast (sub_eq_iff_eq_add'.mp (hb i j))
    have heq : (e * (t.val⁻¹ * s.val) * e⁻¹).l =
        1 + ((m : ℂ) • e.l) * t.val.v * B * ((n : ℂ) • e.v) := by
      rw [mul_l, mul_l, mul_l, inv_l, inv_l, hdiff]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, vl, lv, mul_one, mul_assoc, smul_smul]
      rw [mul_comm (n : ℂ)]
    rw [heq]
    exact one_add_integral (mul_integral (mul_integral (mul_integral hl (hH _ t.property).2) hB) hv)
  refine ⟨Fin r → Fin r → ZMod N, inferInstance, f, fun t s he => ⟨hleft t s he, ?_⟩⟩
  rw [← inv_l, mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, ← mul_assoc]
  exact hleft s t he.symm

theorem relIndex_conjugateGroup (H K : Subgroup (RationalChange r)) :
    (e.conjugateGroup H).relIndex (e.conjugateGroup K) = H.relIndex K :=
  Subgroup.relIndex_map_map_of_injective H K (MulAut.conj e).injective

theorem commensurable_conjugateGroup_iff (H K : Subgroup (RationalChange r)) :
    Subgroup.Commensurable (e.conjugateGroup H) (e.conjugateGroup K) ↔ Subgroup.Commensurable H K := by
  simp only [Subgroup.Commensurable, relIndex_conjugateGroup]

private theorem relIndex_of_integral (hH : ∀ t ∈ H, t.integral)
    (h : ∀ t ∈ H, (e * t * e⁻¹).integral → e * t * e⁻¹ ∈ K) :
    (e⁻¹.conjugateGroup K).relIndex H ≠ 0 := by
  obtain ⟨I, hI, f, hf⟩ := exists_finite_test e hH
  letI := hI
  let S := (e⁻¹.conjugateGroup K).subgroupOf H
  let g : H ⧸ S → I := fun q => f q.out
  have hg : Function.Injective g := by
    intro u v he
    have hh : u.out⁻¹ * v.out ∈ S := by
      change u.out.val⁻¹ * v.out.val ∈ e⁻¹.conjugateGroup K
      rw [mem_conjugateGroup, inv_inv]
      exact h _ (u.out⁻¹ * v.out).property (hf u.out v.out he)
    exact (Quotient.out_eq u).symm.trans ((QuotientGroup.eq.mpr hh).trans (Quotient.out_eq v))
  exact Subgroup.index_ne_zero_iff_finite.mpr (Finite.of_injective g hg)

/-- Conjugation identifying the two groups wherever both lattices
are preserved implies commensurability after the change of basis. -/
theorem commensurable_of_conjugate_integral (hH : ∀ t ∈ H, t.integral) (hK : ∀ t ∈ K, t.integral)
    (hf : ∀ t ∈ H, (e * t * e⁻¹).integral → e * t * e⁻¹ ∈ K)
    (hb : ∀ t ∈ K, (e⁻¹ * t * e).integral → e⁻¹ * t * e ∈ H) :
    Subgroup.Commensurable (e.conjugateGroup H) K := by
  constructor
  · have h := relIndex_of_integral e⁻¹ hK (K := H) (by simpa only [inv_inv] using hb)
    simpa only [inv_inv] using h
  · rw [← e⁻¹.relIndex_conjugateGroup, inv_conjugateGroup]
    exact relIndex_of_integral e hH hf

end ZilberPink.Coordinates.RationalChange
