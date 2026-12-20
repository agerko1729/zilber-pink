import ZilberPink.SectionRatiosActions
import ZilberPink.LineJetGerm

/-!
# A single ambient space for the labeled filtered fibers
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates OrbitDescent
noncomputable section

variable {μ J : Type} [Fintype J] [DecidableEq J] {r : ℕ} {a : Fin r → ℤ} {B : J → Mat r}

def excluded (a : Fin r → ℤ) (i j : Fin r × J) := i.2 ≠ j.2 ∨ a j.1 < a i.1

theorem block_det (B : J → Mat r) : (blockDiagonal B).det ≠ 0 ↔ ∀ j, (B j).det ≠ 0 := by
  simp [det_blockDiagonal,Finset.prod_ne_zero_iff]

theorem block_inv (hb : ∀ j, (B j).det ≠ 0) :
    (blockDiagonal B)⁻¹ = blockDiagonal (fun j => (B j)⁻¹) := by
  apply inv_eq_right_inv
  rw [← blockDiagonal_mul,show (fun j => B j * (B j)⁻¹) = 1 from
    funext fun j => mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hb j)),blockDiagonal_one]

theorem block_copy (B : J → Mat r) (x : μ × (Fin r × J) → ℂ) (u : μ) (i : Fin r) (j : J) :
    copyAction μ (blockDiagonal B) x (u,i,j) = ∑ k, B j i k * x (u,k,j) := by
  change (∑ p : Fin r × J, (if j = p.2 then _ else 0) * _) = _
  rw [Fintype.sum_prod_type]
  simp

private theorem block_maps (hu : ∀ j, upper a (B j)) (i : Fin r × J) :
    (support (excluded a) i).map (copyAction μ (blockDiagonal B)) ≤ support (excluded a) i := by
  rintro _ ⟨x,hx,rfl⟩ u ⟨k,j⟩ h
  rw [block_copy]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : a k < a l
  · rw [hu j k l hl,zero_mul]
  rw [hx u (l,j) (h.imp_right fun hk => (le_of_not_gt hl).trans_lt hk),mul_zero]

variable [Fintype μ] (W : Submodule ℂ (μ × (Fin r × J) → ℂ))

theorem block_ratios_iff (a : Fin r → ℤ) (e : Fin r → μ) :
    PluckerRatios (diagram (excluded a) W) ↔
      ∃ B : J → Mat r, (∀ j, (B j).det ≠ 0 ∧ upper a (B j)) ∧
        AlgebraicSpace (W.map (copyAction μ (blockDiagonal B))) := by
  constructor
  · intro h
    obtain ⟨A,hd,hg,ha⟩ := exists_adapted_of_ratios (excluded a) (fun _ => by simp [excluded])
      (fun i => e i.1) h
    let B : J → Mat r := fun j k l => A (k,j) (l,j)
    have he : A = blockDiagonal B := by
      apply Matrix.ext
      rintro ⟨i,k⟩ ⟨j,l⟩
      by_cases hk : k = l
      · subst l
        exact (blockDiagonal_apply_eq B i j k).symm
      rw [blockDiagonal_apply_ne B i j hk,hg (j,l) (i,k) (.inl (Ne.symm hk))]
    have hb := (block_det B).mp (he ▸ hd)
    rw [he,block_inv hb] at ha
    refine ⟨_,fun j => ⟨((B j).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr (hb j))).ne_zero,?_⟩,ha⟩
    apply LineJet.upper_inverse (hb j)
    exact fun k l hkl => hg (l,j) (k,j) (.inr hkl)
  rintro ⟨B,hb,ha⟩
  have hd := (block_det B).mpr fun j => (hb j).1
  apply (ratios_iff_algebraicSpace _).mpr
  refine ⟨blockDiagonal B,hd,?_⟩
  rintro (_|i)
  · exact ha
  change AlgebraicSpace ((support (excluded a) i).map (copyAction μ (blockDiagonal B)))
  rw [Submodule.eq_of_le_of_finrank_le (block_maps (μ := μ) (fun j => (hb j).2) i)
    (Submodule.equivMapOfInjective _ (copyAction_injective hd) _).finrank_eq.le]
  exact support_algebraic _ _

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
