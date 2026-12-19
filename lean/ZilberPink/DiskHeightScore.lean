import ZilberPink.DiskHeightLower

/-!
# A sheet and its conjugate as one continuous-cutoff test
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Heights
variable {R : Type}

variable [CommRing R] {E : CoeffField} (e : E →+* R) {q n : ℕ} (y : Fin q → R)
    (π : Fin n → Fin q) {U : Set (Vec n)} (C : Cutoff U) (W : Set (Vec q))

open scoped Classical in
def score (σ : R →+* ℂ) : ℝ := if σ.comp e = algebraMap E ℂ ∧ σ ∘ y ∈ W then C.f (σ ∘ y ∘ π) else 0

theorem score_nonneg (σ : R →+* ℂ) : 0 ≤ score e y π C W σ := by
  unfold score
  split_ifs
  · exact (C.bound _).1
  exact le_rfl

def paired (σ : R →+* ℂ) : ℝ := score e y π C W σ + score e y π C W (mirror σ)

theorem paired_mirror (σ : R →+* ℂ) : paired e y π C W (mirror σ) = paired e y π C W σ := by
  unfold paired
  rw [mirror_mirror,add_comm]

variable {i : E}

theorem paired_oriented (hi : (i:ℂ) = Complex.I) {σ : R →+* ℂ} (hσ : Oriented e i σ) :
    paired e y π C W σ = score e y π C W σ := by
  have h : (mirror σ).comp e ≠ algebraMap E ℂ := fun he => hσ.not_mirror ((DFunLike.congr_fun he i).trans hi)
  simp only [paired,score,h,false_and,if_false,add_zero]

theorem lower_paired (hi : (i:ℂ) = Complex.I) (hw : IsOpen W) :
    Lower e i y (paired e y π C W) := by
  have hp (σ : R →+* ℂ) (hσ : Oriented e i σ) : paired e y π C W σ ∈ Set.Icc 0 1 := by
    rw [paired_oriented e y π C W hi hσ]
    unfold score
    split_ifs
    · exact C.bound _
    exact ⟨le_rfl,zero_le_one⟩
  have hf (σ : R →+* ℂ) : paired e y π C W σ ∈ Set.Icc 0 1 := by
    rcases orient e i hi σ with h|h
    · exact hp σ h
    rw [← paired_mirror e y π C W σ]
    exact hp _ h
  refine ⟨hi,hf,paired_mirror e y π C W,fun σ hσ b hb => ?_⟩
  rw [paired_oriented e y π C W hi hσ,score] at hb
  split_ifs at hb with h
  swap
  · exact ⟨Set.univ,isOpen_univ,Set.mem_univ _,fun τ _ _ => hb.trans_le (hf τ).1⟩
  let V := {v : Vec q | b < C.f (v ∘ π)}
  have hV : IsOpen V := isOpen_lt continuous_const (C.f.continuous.comp (continuous_pi fun j => continuous_apply (π j)))
  refine ⟨W ∩ V,hw.inter hV,⟨h.2,hb⟩,fun τ he ht => ?_⟩
  have ho : Oriented e i τ := (DFunLike.congr_fun he i).trans hσ
  rw [paired_oriented e y π C W hi ho,score,if_pos (And.intro (he.trans h.1) ht.1)]
  exact ht.2

open scoped NumberField
theorem paired_avg {F : CoeffField} [NumberField F] (ψ : R →+* F) :
    avg (fun σ => paired e y π C W (σ.comp ψ)) = 2 * avg (weight C π (ψ.comp e) (ψ ∘ y) W) := by
  let m : Equiv.Perm (F →+* ℂ) := ⟨mirror,mirror,mirror_mirror,mirror_mirror⟩
  have h (σ : F →+* ℂ) : score e y π C W (σ.comp ψ) = weight C π (ψ.comp e) (ψ ∘ y) W σ := by
    classical
    rw [weight,Set.indicator_apply]
    unfold score packet
    simp only [Set.mem_setOf_eq,RingHom.comp_assoc]
    congr 1
  have hh (σ : F →+* ℂ) : mirror (σ.comp ψ) = (m σ).comp ψ := rfl
  simp only [avg,paired,hh,h,Finset.sum_add_distrib,Equiv.sum_comp m]
  ring

end Heights
end FieldCover
end
end ZilberPink.Precision.DiskMoments
