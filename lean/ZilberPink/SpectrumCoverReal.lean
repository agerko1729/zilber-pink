import ZilberPink.SpectrumCoverPolynomial

/-!
# Reduction of the universal trace problem to real punctures

The quadratic centered at the real part of a given site sends that
site and the real axis to real values. Its only critical value is zero.
-/

namespace ZilberPink.ScottMotion

open Set Function Coordinates PathCover Fuchsian AffineLine
open Fuchsian.Infinitesimal.Equations.Filtered
noncomputable section

variable {P Q : Finset ℂ}

namespace RealSites
open Polynomial

def AllReal (P : Finset ℂ) : Prop := ∀ z ∈ P, z.im = 0

private theorem make_real (h : ∀ P, AllReal P → OmissionTest P) (k : ℕ) (S T : Finset ℂ)
    (hk : S.card ≤ k) (hT : AllReal T) : OmissionTest (S ∪ T) := by
  induction k generalizing S T with
  | zero =>
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk),Finset.empty_union]
    exact h T hT
  | succ k ih =>
    by_cases hh : S.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.empty_union]
      exact h T hT
    obtain ⟨x,hx⟩ := hh
    let p := (X-C (x.re:ℂ))^2
    have hv (z : ℂ) : p.eval z = (z-(x.re:ℂ))^2 := by simp [p]
    let S' := (S.erase x).image p.eval
    let T' := insert 0 (insert (p.eval x) (T.image p.eval))
    have hs : S'.card ≤ k := by
      have ht := Finset.card_erase_lt_of_mem hx
      exact Finset.card_image_le.trans (by omega)
    have ht : AllReal T' := by
      intro z hz
      simp only [T',Finset.mem_insert,Finset.mem_image] at hz
      rcases hz with rfl|rfl|⟨y,hy,rfl⟩
      · rfl
      · simp [hv,pow_two,Complex.mul_im]
      · simp [hv,pow_two,Complex.mul_im,hT y hy]
    apply (ih S' T' hs ht).of_polynomial p (by simp [p,natDegree_pow])
    · intro t h'
      rcases Finset.mem_union.mp h' with hu|hu
      · by_cases he : t = x
        · exact Finset.mem_union_right _ (by simp [he,T'])
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨he,hu⟩))
      exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ hu)))
    intro z hz
    have he : z-(x.re:ℂ) = 0 := by simpa [p,derivative_pow] using hz
    rw [hv,he,zero_pow (by decide)]
    exact Finset.mem_union_right _ (Finset.mem_insert_self ..)

theorem of_real (h : ∀ P, AllReal P → OmissionTest P) (P : Finset ℂ) : OmissionTest P := by
  simpa only [Finset.union_empty] using make_real h P.card P ∅ le_rfl (by simp [AllReal])

end RealSites
end
end ZilberPink.ScottMotion
