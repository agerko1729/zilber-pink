import ZilberPink.TRRelativeHom

/-!
# Composing matrix homomorphisms on varying subgroups

The first map need only preserve invertibility on the source
groups. Express every entry of the second map using the
determinant of the inverse, then evaluate this inverse
using the first map at the inverse source matrix. The
resulting extension works simultaneously on all subgroups
where the two given maps compose.
-/

namespace ZilberPink.Coordinates

open Set MatrixWords

variable {r s t : ℕ}

namespace FrameRegular

variable {f g : Mat r → ℂ}

theorem congr_gl (hf : FrameRegular f) (h : ∀ A : Mat r, A.det ≠ 0 → g A = f A) : FrameRegular g := by
  obtain ⟨p, q, hp⟩ := hf
  exact ⟨p, q, fun A hA => ⟨(hp A hA).1, (h A hA).trans (hp A hA).2⟩⟩

theorem pow (hf : FrameRegular f) (m : ℕ) : FrameRegular (fun A => f A ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using const (r := r) 1
  | succ m ih => simpa only [pow_succ] using ih.mul hf

theorem exists_inverse_formula (hf : FrameRegular f) :
    ∃ (p : Pol r) (m : ℕ), ∀ A B : Mat r, A * B = 1 → f A = eval A p * B.det ^ m := by
  have hk : GroupRegular {A : Mat r | A.det ≠ 0} f := by
    obtain ⟨p, q, hp⟩ := hf
    exact fun A hA => ⟨p, q, (hp A hA).1, fun B hB _ => (hp B hB).2⟩
  obtain ⟨p, q, m, he, hp⟩ := hk.exists_det_formula (fun _ _ h => h)
  refine ⟨p, m, fun A B h => ?_⟩
  have hd : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  have hA : A.det ≠ 0 := by intro hn; rw [hn, zero_mul] at hd; exact zero_ne_one hd
  rw [← hp A hA, he, mul_assoc, ← mul_pow, hd, one_pow, mul_one]

theorem of_inv (hf : FrameRegular f) : FrameRegular (fun A : Mat r => f A⁻¹) := by
  obtain ⟨p, m, hp⟩ := hf.exists_inverse_formula
  have he : FrameRegular (fun A : Mat r => eval A⁻¹ p) :=
    eval_polynomial (fun ij : Fin r × Fin r => inv_entry ij.1 ij.2) p
  have hd : FrameRegular (fun A : Mat r => A.det) := det entry
  exact (he.mul (hd.pow m)).congr_gl fun A hA => hp _ _ (Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA))

end FrameRegular

namespace RegularHom

variable {φ : Mat r → Mat s} {ψ : Mat s → Mat t}

/-- One extension of the composite for every compatible pair of groups. -/
theorem exists_composite (hφ : ∀ i j, FrameRegular (fun A => φ A i j))
    (hψ : ∀ i j, FrameRegular (fun A => ψ A i j)) : ∃ F : Mat r → Mat t,
    ∀ {G H}, RationalGroup G → RegularHom G φ → RegularHom H ψ → MapsTo φ G H →
      RegularHom G F ∧ EqOn F (ψ ∘ φ) G := by
  choose p m he using fun i j => (hψ i j).exists_inverse_formula
  let F : Mat r → Mat t := fun A i j => eval (φ A) (p i j) * (φ A⁻¹).det ^ m i j
  have hr (i j : Fin t) : FrameRegular (fun A => F A i j) := by
    have hh : FrameRegular (fun A => eval (φ A) (p i j)) :=
      FrameRegular.eval_polynomial (fun ij : Fin s × Fin s => hφ ij.1 ij.2) (p i j)
    exact hh.mul (((FrameRegular.det hφ).of_inv).pow _)
  refine ⟨F, fun {G H} hg hf hk hm => ?_⟩
  have he' (A : Mat r) (hA : A ∈ G) : F A = ψ (φ A) := by
    obtain ⟨B, hB, hAB, _⟩ := hg.inverse_mem A hA
    have ht : φ A * φ A⁻¹ = 1 := by rw [Matrix.inv_eq_right_inv hAB, ← hf.mul A hA B hB, hAB, hf.one]
    ext i j
    exact (he i j _ _ ht).symm
  refine ⟨⟨hr, ?_, ?_, ?_⟩, fun _ hA => he' _ hA⟩
  · rw [he' _ hg.one_mem, hf.one, hk.one]
  · intro A hA B hB
    rw [he' _ (hg.mul_mem A hA B hB), he' A hA, he' B hB, hf.mul A hA B hB, hk.mul _ (hm hA) _ (hm hB)]
  · intro σ A hA
    rw [he' _ (hg.map_mem σ hA), he' A hA, hf.map σ A hA, hk.map σ _ (hm hA)]

end RegularHom
end ZilberPink.Coordinates
