import ZilberPink.DiskHeightDifference

/-!
# Orienting complex points and approximating their coordinates
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Heights
variable {R : Type}

variable [CommRing R]

def mirror (σ : R →+* ℂ) := (starRingEnd ℂ).comp σ

theorem mirror_mirror (σ : R →+* ℂ) : mirror (mirror σ) = σ :=
  RingHom.ext fun x => star_star (σ x)

def sizes (σ : R →+* ℂ) : R → ℝ := fun x => ‖σ x‖

theorem mirror_sizes (σ : R →+* ℂ) : sizes (mirror σ) = sizes σ :=
  funext fun x => norm_star (σ x)

variable {E : CoeffField} (e : E →+* R) (i : E)

def Oriented (σ : R →+* ℂ) : Prop := σ (e i) = Complex.I

theorem orient (hi : (i:ℂ) = Complex.I) (σ : R →+* ℂ) :
    Oriented e i σ ∨ Oriented e i (mirror σ) := by
  have h : i^2 = -1 := Subtype.ext (by change (i:ℂ)^2 = -1; rw [hi,Complex.I_sq])
  have h' : σ (e i)^2 = Complex.I^2 := by
    rw [← map_pow,← map_pow,h,Complex.I_sq,map_neg,map_one,map_neg,map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h₁|h₂
  · exact Or.inl h₁
  right
  change (starRingEnd ℂ) (σ (e i)) = Complex.I
  simp [h₂]

theorem Oriented.not_mirror {e : E →+* R} {i : E} {σ : R →+* ℂ} (h : Oriented e i σ) :
    ¬ Oriented e i (mirror σ) := by
  intro h'
  change (starRingEnd ℂ) (σ (e i)) = Complex.I at h'
  rw [h,Complex.conj_I] at h'
  have := congrArg Complex.im h'
  norm_num at this

theorem near_complex (z : ℂ) {δ : ℝ} (hd : 0 < δ) :
    ∃ x : R, ∀ σ : R →+* ℂ, Oriented e i σ → dist z (σ x) < δ := by
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show z.re-δ/2 < z.re by linarith)
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn (show z.im-δ/2 < z.im by linarith)
  refine ⟨e ((r:E) + s*i),fun σ h => ?_⟩
  change dist z ((σ.comp e) ((r:E) + s*i)) < δ
  rw [map_add,map_mul,map_ratCast,map_ratCast,show (σ.comp e) i = Complex.I from h,dist_eq_norm]
  have he : z - ((r:ℂ) + s*Complex.I) = (↑(z.re-r : ℝ):ℂ) + (↑(z.im-s : ℝ):ℂ)*Complex.I := by
    push_cast
    linear_combination - (Complex.re_add_im z)
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hr'.le),abs_of_nonneg (sub_nonneg.mpr hs'.le)]
  linarith

end Heights
end FieldCover
end
end ZilberPink.Precision.DiskMoments
