import ZilberPink.YAAction

/-!
# The squaring law for actual continuous pointed systems

The divided difference block supplies the two extra digits for the
substituted words. Normalization gives the same precision for the
difference of the two change-of-basis matrices.
-/

namespace ZilberPink.Trace.Markings
open Matrix
noncomputable section

variable {W F H D T Γ : Type*} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
  [Fintype D] [DecidableEq D] [Fintype T] (M : Markings W F H D T Γ)

theorem change_difference (g : M.kernel) {x y : M.State} {n : ℕ}
    (h : Agree (red n) M.u (M.ordinary x) (M.ordinary y)) :
    (red (n+2)).mapMatrix (M.change g y : Matrix D D ℤ_[2]) =
      (red (n+2)).mapMatrix (M.change g x : Matrix D D ℤ_[2]) := by
  let f := red (n+2)
  let C := basisMatrix M.e (M.ι ∘ M.w) M.b
  have he : f.mapMatrix (C y.full (M.subst g)) - f.mapMatrix (C x.full (M.subst g)) =
      f.mapMatrix (C y.full (MonoidHom.id F)) - f.mapMatrix (C x.full (MonoidHom.id F)) := by
    ext i j
    simp only [Matrix.sub_apply, C, basisMatrix_map, ← Finset.sum_sub_distrib, ← mul_sub]
    apply Finset.sum_congr rfl
    intro a _
    have ht := fixed_difference g.property x.continuous y.continuous
      (M.red_of_agree h) (M.ι (M.w a))
    rw [map_sub, map_sub] at ht
    exact congrArg (fun B => f (M.b j a) * B i M.e) ht
  dsimp only [C] at he
  rw [x.normalized.basisMatrix_id, y.normalized.basisMatrix_id, sub_self, sub_eq_zero] at he
  rw [M.change_val, M.change_val]
  exact he

theorem displacement (g : M.kernel) :
    DisplacementBound (fun x => entries M.u (M.ordinary x)) (g • ·) := by
  intro n _ x y hxy
  have h := agree_iff.mpr hxy
  have hc := M.change_mod_four g x
  have he := M.change_difference g h
  funext a
  have heq : red (n+2) (entries M.u (M.ordinary (g • y)) a - entries M.u (M.ordinary (g • x)) a) =
      red (n+2) (entries M.u (M.ordinary y) a - entries M.u (M.ordinary x) a) := by
    rcases a with j | ⟨k,i,j⟩
    · exact row_difference hc he h.1 j
    · have ht := fixed_difference g.property x.continuous y.continuous
        (M.red_of_agree h) (M.ι (M.u k))
      have hm := conjugated_difference hc he (M.red_of_agree h _) ht
      exact congrArg (fun A => A i j) hm
  simp only [digits, Pi.sub_apply, map_sub] at heq ⊢
  linear_combination -heq

/-- The normalized action of the finite-index substitution kernel
increases each finite depth by exactly one under squaring. -/
theorem depth_powers {g : M.kernel} {x : M.State} {n : ℕ}
    (hd : ExactDepth n (entries M.u (M.ordinary (g • x))) (entries M.u (M.ordinary x))) :
    2 ≤ n ∧ ∀ j : ℕ, ExactDepth (n+j) (entries M.u (M.ordinary (g^(2^j) • x)))
      (entries M.u (M.ordinary x)) :=
  Trace.depth_powers M.displacement (agree_iff.mp (M.agree_four g x)) hd

end
end ZilberPink.Trace.Markings
