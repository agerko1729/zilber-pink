import ZilberPink.CuspBranchesPrincipal
import ZilberPink.CuspBranchesLower

/-!
# Pairs with a dominant coordinate and arbitrary positive orders
-/

namespace ZilberPink.Legendre.CuspBranches

open Filter CM Delta Set CuspBalance
open scoped Topology
noncomputable section

def Dominant (n : ℕ) (x y : ℂ) : Prop :=
  x ∈ exceptional ∧ y ∈ exceptional ∧ discIndex x ≤ n ∧ discIndex y ≤ n ∧
    (jInvariant x = modulus n ∨ jInvariant y = modulus n)

theorem exists_dominant {x y : ℂ} (hx : x ∈ exceptional) (hy : y ∈ exceptional) :
    ∃ σ : ℂ ≃+* ℂ, Dominant (max (discIndex x) (discIndex y)) (σ x) (σ y) := by
  have h (σ : ℂ ≃+* ℂ) : discIndex (σ x) ≤ max (discIndex x) (discIndex y) ∧
      discIndex (σ y) ≤ max (discIndex x) (discIndex y) := by
    rw [discIndex_stable hx,discIndex_stable hy]
    exact ⟨le_max_left ..,le_max_right ..⟩
  rcases le_total (discIndex x) (discIndex y) with hl | hl
  · obtain ⟨σ,hσ⟩ := conjugate_dominant hy
    exact ⟨σ,exceptional_stable hx σ,exceptional_stable hy σ,(h σ).1,(h σ).2,.inr (by rw [max_eq_right hl]; exact hσ)⟩
  obtain ⟨σ,hσ⟩ := conjugate_dominant hx
  exact ⟨σ,exceptional_stable hx σ,exceptional_stable hy σ,(h σ).1,(h σ).2,.inl (by rw [max_eq_left hl]; exact hσ)⟩

theorem Dominant.size {n : ℕ} {x y : ℂ} (h : Dominant n x y) : ‖modulus n‖ ≤ size (jInvariant x)*size (jInvariant y) := by
  rcases h.2.2.2.2 with hx | hy
  · rw [← hx]
    exact (norm_le_size _).trans (le_mul_of_one_le_right (size_pos _).le (one_le_size _))
  rw [← hy]
  exact (norm_le_size _).trans (le_mul_of_one_le_left (size_pos _).le (one_le_size _))

variable {d e : ℕ}

private theorem gap_left (hd : 0 < d) (he : 0 < e) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ y ∈ exceptional, discIndex y ≤ n →
      ¬ Matched (budget d e) (modulus n) (jInvariant y) →
      max (size (modulus n)^d) (size (jInvariant y)^e) ≤ K*n*|‖modulus n‖^d - ‖jInvariant y‖^e| := by
  obtain ⟨K,hK,h⟩ := principal_gap hd he
  refine ⟨K,hK,?_⟩
  filter_upwards [h,principal_large 768 1 0] with n hn hp y hy hm h'
  have hl : 1 ≤ ‖modulus n‖ := by simpa only [pow_zero,mul_one,modulus] using hp.le
  have hJ := J_patch _ (Patch.covers hy.1 hy.2.1)
  have ht := hn _ hm _ (primitivePoints_subset _ (mem_discIndex hy).2) (by rwa [hJ])
  rw [hJ] at ht
  rw [size,max_eq_right hl,size]
  rcases le_total 1 ‖jInvariant y‖ with hu | hu
  · rwa [max_eq_right hu]
  rw [max_eq_left hu,one_pow,max_eq_left (one_le_pow₀ hl)]
  exact (le_max_left ..).trans ht

def limitDet (d e : ℕ) := max (budget d e) (budget e d)

theorem gap_factor (hd : 0 < d) (he : 0 < e) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ x y : ℂ, Dominant n x y →
      ¬ Matched (limitDet d e) (jInvariant x) (jInvariant y) → ∀ u : ℂ, ‖u‖ = 1 →
      max (size (jInvariant x)^d) (size (jInvariant y)^e) ≤ K*n*‖jInvariant x^d - u*jInvariant y^e‖ := by
  obtain ⟨A,hA,ha⟩ := gap_left hd he
  obtain ⟨B,hB,hb⟩ := gap_left he hd
  refine ⟨max A B,hA.trans_le (le_max_left ..),?_⟩
  filter_upwards [ha,hb] with n ha hb x y h h' u hu
  have hgap := abs_norm_sub_norm_le (jInvariant x^d) (u*jInvariant y^e)
  rw [norm_pow,norm_mul,norm_pow,hu,one_mul] at hgap
  apply le_trans _ (mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ max A B*(n:ℝ)))
  rcases h with ⟨hx,hy,h₁,h₂,hl | hl⟩
  · rw [hl] at h' ⊢
    refine (ha y hy h₂ (fun hr => h' (hr.mono (le_max_left ..)))).trans ?_
    gcongr
    exact le_max_left ..
  rw [hl] at h' ⊢
  rw [max_comm (size _ ^ d),abs_sub_comm]
  refine (hb x hx h₁ (fun hr => h' (hr.symm.mono (le_max_right ..)))).trans ?_
  gcongr
  exact le_max_right ..

end
end ZilberPink.Legendre.CuspBranches
