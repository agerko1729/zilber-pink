import ZilberPink.BoundaryPositivitySteps

/-! A continuous choice of a real splitting for flags near a polarized one. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Filter Set SplitAnalytic
open scoped Topology
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {w p : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : Mat r}

def part (w : ℤ) (a : Fin r → ℤ) (H T : Mat r) (p : ℤ) :=
  opposite a H T p + (opposite a H T (w-p)).map (starRingEnd ℂ) - 1

theorem part_apply (T : Mat r) (v : Vec r) :
    (part w a H T p).mulVec v = (opposite a H T p).mulVec v +
      star ((opposite a H T (w-p)).mulVec (star v)) - v := by
  rw [part,sub_mulVec,add_mulVec,one_mulVec,←star_apply,star_star]

theorem part_star (T : Mat r) (v : Vec r) :
    star ((part w a H T p).mulVec v) = (part w a H T (w-p)).mulVec (star v) := by
  simp only [part_apply,star_sub,star_add,star_star,sub_sub_cancel]
  rw [add_comm]

theorem part_mem (h : Polarized w a Q H) (p : ℤ) :
    ∀ᶠ T : Mat r in 𝓝 1, ∀ v : Vec r, (part w a H T p).mulVec v ∈ step a (T*H) p := by
  filter_upwards [opposite_blocks h p,opposite_blocks h (w-p)] with T h₁ h₂ v
  have he : star (star v - (opposite a H T (w-p)).mulVec (star v)) ∈ step a (T*H) p := by
    obtain ⟨u,hu,hv⟩ := (h₂ (star v)).2
    refine ⟨u,fun i hi => hu i ?_,hv⟩
    change ¬p ≤ a i at hi
    change ¬w+1-(w-p) ≤ a i
    omega
  have hm := (stepSpace a (T*H) p).sub_mem (h₁ v).1 he
  rw [star_sub,star_star] at hm
  rw [part_apply]
  convert hm using 1; abel

def splitting (w : ℤ) (a : Fin r → ℤ) (H T : Mat r) : Mat r :=
  fun i j => (part w a H T (a j)).mulVec (H.col j) i

theorem splitting_one (h : Polarized w a Q H) : splitting w a H 1 = H := by
  ext i j
  have hv : H.col j ∈ piece a H (a j) := column_in_piece a H j
  rw [splitting,part_apply,opposite,opposite,adapted_one,adapted_one,
    projector_fixes a H h.basis _ (piece_le_step le_rfl hv),
    projector_fixes a H h.basis _ (piece_le_step le_rfl (h.realForm _ _ hv)),star_star,add_sub_cancel_right]
  rfl

theorem splitting_continuous (h : Polarized w a Q H) : ContinuousAt (splitting w a H) 1 := by
  have ht (p : ℤ) (v : Vec r) : ContinuousAt (fun T => (opposite a H T p).mulVec v) 1 :=
    (show Continuous (fun M : Mat r => M.mulVec v) by fun_prop).continuousAt.comp (opposite_continuous h.basis p)
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  simp only [splitting,part_apply]
  exact (continuous_apply i).continuousAt.comp
    (((ht _ _).add (ht _ _).star).sub continuousAt_const)

theorem splitting_piece (T : Mat r) :
    piece a (splitting w a H T) p = (part w a H T p).mulVec '' piece a H p := by
  unfold piece
  rw [←columnSpace_mul]
  have he (u : Vec r) (hu : ∀ i, a i ≠ p → u i = 0) :
      (splitting w a H T).mulVec u = (part w a H T p * H).mulVec u := by
    funext i
    simp only [mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : a j = p
    · simp only [splitting,hj];rfl
    rw [hu j hj,mul_zero,mul_zero]
  ext v
  exact ⟨fun ⟨u,hu,hv⟩ => ⟨u,hu,(he u hu).symm.trans hv⟩,fun ⟨u,hu,hv⟩ => ⟨u,hu,(he u hu).trans hv⟩⟩

theorem splitting_real (h : Polarized w a Q H) (T : Mat r) (p : ℤ) (v : Vec r)
    (hv : v ∈ piece a (splitting w a H T) p) : star v ∈ piece a (splitting w a H T) (w-p) := by
  rw [splitting_piece] at hv ⊢
  obtain ⟨u,hu,rfl⟩ := hv
  exact ⟨star u,h.realForm _ _ hu,(part_star T u).symm⟩

theorem splitting_steps (h : Polarized w a Q H) :
    ∀ᶠ T : Mat r in 𝓝 1, (splitting w a H T).det ≠ 0 ∧
      ∀ p, step a (T*H) p = step a (splitting w a H T) p := by
  have hd : (splitting w a H 1).det ≠ 0 := by rw [splitting_one h];exact h.basis
  have hc := continuous_id.matrix_det.continuousAt.comp (splitting_continuous h)
  have he : ∀ᶠ T : Mat r in 𝓝 1, ∀ j, (splitting w a H T).col j ∈ step a (T*H) (a j) :=
    eventually_all.mpr fun j => (part_mem h (a j)).mono fun T ht => ht (H.col j)
  filter_upwards [hc.eventually_ne hd,he,continuous_id.matrix_det.continuousAt.eventually_ne
    (show (1 : Mat r).det ≠ 0 by simp)] with T ht he hn
  exact ⟨ht,same_steps (by rw [det_mul];exact mul_ne_zero hn h.basis) ht he⟩

end
end ZilberPink.Coordinates.BoundaryPositivity
