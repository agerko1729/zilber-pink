import ZilberPink.SpectrumCoverBelyi

/-!
# Normalized real configurations under positive powers
-/

namespace ZilberPink.ScottMotion

open Set Function Coordinates PathCover Fuchsian AffineLine
open Fuchsian.Infinitesimal.Equations.Filtered
noncomputable section

variable {P Q : Finset ℂ}

namespace RealSites
open Polynomial

variable {n : ℕ}

def raised (P : Finset ℂ) (n : ℕ) : Finset ℂ := P.image (· ^ n)

theorem Normalized.raised (h : Normalized P) (hn : 0 < n) : Normalized (raised P n) := by
  let p : Polynomial ℚ := X^n
  have hp : 0 < p.natDegree := by simpa [p] using hn
  have he (z : ℂ) : Belyi.value p z = z^n := by simp [p,Belyi.value]
  refine ⟨Finset.mem_image.mpr ⟨0,h.1,zero_pow hn.ne'⟩,
    Finset.mem_image.mpr ⟨1,h.2.1,one_pow _⟩,?_,?_⟩
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    exact Complex.conj_eq_iff_im.mp (by rw [map_pow,Complex.conj_eq_iff_im.mpr (h.2.2.1 z hz)])
  intro t ht ha
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
  rcases h.2.2.2 z hz (Belyi.algebraic_of_value hp (by rwa [he])) with rfl|rfl
  · exact .inl (zero_pow hn.ne')
  exact .inr (one_pow _)

theorem of_raised (h : Normalized P) (hn : 0 < n) (ht : OmissionTest (raised P n)) : OmissionTest P := by
  apply ht.of_polynomial (X^n) (by simpa using hn)
  · intro z hz
    simp only [eval_pow,eval_X]
    exact Finset.mem_image_of_mem _ hz
  intro z hz
  have he : z = 0 := by
    by_contra hh
    simp [derivative_pow,hh,hn.ne'] at hz
  simp only [eval_pow,eval_X,he,zero_pow hn.ne']
  exact (h.raised hn).1

theorem of_nonnegative (h : ∀ P, Normalized P → (∀ x ∈ P, 0 ≤ x.re) → OmissionTest P) (P : Finset ℂ) :
    OmissionTest P := by
  apply of_normalized _ P
  intro T ht
  apply of_raised ht (n:=2) (by decide)
  apply h _ (ht.raised (by decide))
  intro z hz
  obtain ⟨t,hv,rfl⟩ := Finset.mem_image.mp hz
  simp only [pow_two,Complex.mul_re,ht.2.2.1 t hv,mul_zero,sub_zero]
  exact mul_self_nonneg _

end RealSites
end
end ZilberPink.ScottMotion
