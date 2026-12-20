import ZilberPink.RealCMDirections
import ZilberPink.CMGaloisMatch

/-!
# Even power sums of singular moduli

A bounded value of a real-anisotropic homogeneous function on all
conjugate tuples precludes a real direction. For even power sums
it suffices to prescribe the value as an arbitrary complex number.
-/

namespace ZilberPink.Legendre.RealCM

open Set Coordinates
noncomputable section
variable {k n : ℕ}

theorem no_direction_of_bounded {A : Set (Vec k)} {f : Vec k → ℂ} {C : ℝ}
    (hf : Continuous f) (hn : 0 < n) (hs : ∀ (a : ℝ) v, f (a • v) = (a:ℂ)^n * f v)
    (hr : ∀ v, ‖v‖ = 1 → (∀ i, (v i).im = 0) → f v ≠ 0)
    (hb : ∀ y ∈ A, ‖f y‖ ≤ C) : ¬ HasRealDirection A := by
  rintro ⟨v,hv,hi,hm⟩
  have hc : IsClosed {x : ℝ × Vec k | ‖f x.2‖ ≤ x.1^n*C} :=
    isClosed_le (hf.comp continuous_snd).norm ((continuous_fst.pow n).mul continuous_const)
  have h : ‖f v‖ ≤ (0:ℝ)^n * C := closure_minimal (fun x hx => by
    obtain ⟨y,hy,hx,he⟩ := hx
    change ‖f x.2‖ ≤ _
    rw [he,hs,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hx.le]
    exact mul_le_mul_of_nonneg_left (hb y hy) (pow_nonneg hx.le _)) hc hm
  rw [zero_pow hn.ne',zero_mul] at h
  exact (hr v hv hi) (norm_le_zero_iff.mp h)

def evenSum (n : ℕ) (v : Vec k) : ℂ := ∑ i, (v i)^(2*n)

theorem evenSum_real (v : Vec k) (hv : ‖v‖ = 1)
    (hi : ∀ i, (v i).im = 0) : evenSum n v ≠ 0 := by
  have hr (i) : ((v i).re : ℂ) = v i := Complex.ext rfl (hi i).symm
  intro he
  have hh : ∑ i, ((v i).re^2)^n = 0 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum,Complex.ofReal_pow,hr,Complex.ofReal_zero,evenSum,pow_mul] using he
  have hz : v = 0 := by
    funext i
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => pow_nonneg (sq_nonneg (v j).re) n)).mp hh i (Finset.mem_univ _)
    have hp : (v i).re = 0 := by
      by_contra hg
      exact pow_ne_zero _ (pow_ne_zero _ hg) h
    exact Complex.ext hp (hi i)
  rw [hz,norm_zero] at hv
  exact zero_ne_one hv

theorem finite_even_sum (k n : ℕ) (hn : 0 < n) (c : ℂ) :
    (simultaneous {v : Vec k | evenSum n v = c}).Finite := by
  let A : Set (Vec k) := {v | evenSum n v = c}
  change (simultaneous A).Finite
  by_cases he : (simultaneous A).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp he]
    exact finite_empty
  obtain ⟨u,hu,he⟩ := he
  have hc : IsAlgebraic ℚ c := by
    rw [←show evenSum n (jInvariant ∘ u) = c from he]
    apply mem_algebraicClosure_iff.mp
    exact (algebraicClosure ℚ ℂ).sum_mem fun i _ =>
      (algebraicClosure ℚ ℂ).toSubalgebra.pow_mem (mem_algebraicClosure_iff.mpr (exceptional_j_algebraic (hu i))) (2*n)
  obtain ⟨C,hC⟩ := ((finite_conjugates hc).image norm).bddAbove
  apply finite_of_no_real_direction
  apply no_direction_of_bounded (C:=C) (f:=evenSum n)
    (continuous_finsetSum _ (fun i _ => (continuous_apply i).pow _))
    (show 0 < 2*n from Nat.mul_pos (by decide) hn) _ (fun v h h' => evenSum_real v h h')
  · rintro _ ⟨v,hv,σ,rfl⟩
    have hh : evenSum n (σ ∘ v) = σ c := by
      rw [←show evenSum n v = c from hv]
      simp only [evenSum,Function.comp_apply,map_sum,map_pow]
    rw [hh]
    exact hC ⟨_,⟨σ,rfl⟩,rfl⟩
  · intro a v
    simp only [evenSum,Pi.smul_apply,Complex.real_smul,mul_pow,Finset.mul_sum]

theorem finite_singular_even_sum (k n : ℕ) (hn : 0 < n) (c : ℂ) :
    {v : Vec k | (∀ i, v i ∈ Andre.singular) ∧ evenSum n v = c}.Finite := by
  refine ((finite_even_sum k n hn c).image (fun u => jInvariant ∘ u)).subset ?_
  rintro v ⟨he,hv⟩
  rw [Andre.singular_eq] at he
  choose u hu h' using he
  have ht : jInvariant ∘ u = v := funext h'
  exact ⟨u,⟨hu,ht.symm ▸ hv⟩,ht⟩

end
end ZilberPink.Legendre.RealCM
