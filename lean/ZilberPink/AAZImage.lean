import ZilberPink.AAZRing
import ZilberPink.ZLProject

/-!
# Projective equations from low polynomial coordinates
-/

namespace ZilberPink.Precision

open Filter MvPolynomial Coordinates
noncomputable section

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {ι : Type} [Fintype ι] {n m : ℕ}

theorem lowHeightList_image (hu : Tendsto u (I : Filter ℕ) atTop) (t : ℕ → ι → MvPolynomial (Fin n) ℂ)
    (h : ∀ i, LowHeight I u (fun a => t a i)) : LowHeightList I u (fun a => Finset.univ.image (t a)) := by
  intro p hp
  let f := fun a (j : Option ι) => j.elim 0 (t a)
  have he : ∀ᶠ a in (I : Filter ℕ), ∃ j, f a j = p a := by
    refine .of_forall fun a => ?_
    rcases hp a with ha | ha
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
      exact ⟨some i,hi⟩
    · exact ⟨none,ha.symm⟩
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp he
  cases j with
  | none => exact lowHeight_congr (lowHeight_zero hu) hj
  | some i => exact lowHeight_congr (h i) hj

theorem exists_low_projective_tests (hu : Tendsto u (I : Filter ℕ) atTop) (i : Fin n ↪ Fin m)
    (P : ℕ → ι → MvPolynomial (Fin m) ℂ) (S : ℕ → ι → MvPolynomial (Fin n) ℂ)
    (hP : ∀ j, LowHeight I u (fun a => P a j)) (hS : ∀ j, LowHeight I u (fun a => S a j)) :
    ∃ E : ℕ → Finset (MvPolynomial (Fin m) ℂ), LowHeightList I u E ∧
      ∀ a (w : Fin m → ℂ), (∀ p ∈ E a, eval w p = 0) ↔
        ∀ j k, eval w (P a j) * eval (w ∘ i) (S a k) = eval w (P a k) * eval (w ∘ i) (S a j) := by
  let e := fun a (t : ι × ι) => P a t.1 * rename i (S a t.2) - P a t.2 * rename i (S a t.1)
  have hl (t : ι × ι) : LowHeight I u (fun a => e a t) :=
    (hP t.1).mul_sub_mul ((hS t.2).rename i) (hP t.2) ((hS t.1).rename i) hu
  refine ⟨fun a => Finset.univ.image (e a),lowHeightList_image hu e hl,fun a w => ?_⟩
  simp only [Finset.forall_mem_image,Finset.mem_univ,forall_true_left,Prod.forall,
    e,eval_sub,eval_mul,eval_rename,sub_eq_zero]

end
end ZilberPink.Precision
