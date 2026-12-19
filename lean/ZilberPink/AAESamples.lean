import ZilberPink.AAEVelocity
import ZilberPink.AAEResidual

/-!
# A criterion on the projected unit tangent vectors

After choosing a representative with gap, only the gradients of the
constrained implicit equations need to be controlled at the original
points. Their sizes are tested on the unit ball in projected
coordinates. The original chart velocities need no quantitative bounds.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates MvPolynomial
noncomputable section

variable {n m k b : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {x z : ℕ → Vec m} (N : MaximalSystem L u z)
    {P : ℕ → Matrix (Fin n) (Fin m) ℂ} {H : ℕ → Matrix (Fin m) (Fin n) ℂ}
    {A : ℕ → Matrix (Fin b) (Fin m) ℂ} {v : ℕ → Matrix (Fin m) (Fin k) ℂ}

def SmallOnProjectedBall (g : ℝ) (x : ℕ → Vec m) (P : ℕ → Matrix (Fin n) (Fin m) ℂ)
    (v : ℕ → Matrix (Fin m) (Fin k) ℂ) : Prop :=
  ∀ i ∈ N.s, ∀ w : ℕ → Vec m, (∀ᶠ a in (L : Filter ℕ),
    w a ∈ (v a).mulVecLin.range ∧ ∀ j, ‖(P a).mulVec (w a) j‖ ≤ 1) →
    Negligible L u g (fun a => polyDiff (N.p a i) (x a) (w a))

/-- One finite list bound for all projected unit tangents implies the
criterion. It can be imposed before the representative is chosen. -/
theorem smallOnProjectedBall_of_cubic {C : ℕ → ℝ}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hx : ∀ i, Moderate L u g (fun a => x a i))
    (hc : ∀ i, Negligible L u g (fun a => x a i - z a i))
    (hC : Moderate L u g (fun a => (C a : ℂ)))
    (h : ∀ᶠ a in (L : Filter ℕ), 0 ≤ C a ∧ ∀ f ∈ tests (Fin m) (u a), C a * ‖eval (x a) f‖ ≤ 1 →
      ∀ w ∈ (v a).mulVecLin.range, (∀ j, ‖(P a).mulVec w j‖ ≤ 1) →
        ‖polyDiff f (x a) w‖ ^ 3 ≤ 8 * (C a * ‖eval (x a) f‖)) : N.SmallOnProjectedBall g x P v := by
  intro i hi w hw
  have hn : Negligible L u g (fun a => eval (x a) (N.p a i)) := by
    apply ((N.system.low i).eval hu hx hc).2.congr
    filter_upwards [N.system.zero] with a h
    rw [h i hi,sub_zero]
  apply Sampling.negligible_of_cubic hu hC _ hn
  filter_upwards [h,hw,(N.system.low i).eventually_tests] with a h hw ht
  exact ⟨h.1,fun he => h.2 _ ht he _ hw.1 hw.2⟩

/-- The supplied horizontal equations persist after normalization.
The projected columns have a constant left inverse along the ultrafilter. -/
theorem exists_normalized_samples (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hx : ∀ i, Moderate L u g (fun a => x a i))
    (hc : ∀ i, Negligible L u g (fun a => x a i - z a i)) (hz : Gap L u g z)
    (hi : ∀ᶠ a in (L : Filter ℕ), LinearIndependent ℂ (P a * v a).col)
    (hm : ∀ i j, Moderate L u g (fun a => H a i j))
    (he : ∀ᶠ a in (L : Filter ℕ), v a = H a * (P a * v a))
    (hA : ∀ᶠ a in (L : Filter ℕ), A a * v a = 0) (hr : N.SmallOnProjectedBall g x P v) :
    ∃ (W : ℕ → Matrix (Fin m) (Fin k) ℂ) (Q : Matrix (Fin k) (Fin n) ℂ),
      Samples L u g x W ∧ ∀ᶠ a in (L : Filter ℕ), A a * W a = 0 ∧ Q * (P a * W a) = 1 ∧
        (W a).mulVecLin.range = (v a).mulVecLin.range := by
  obtain ⟨s,R,hv,h⟩ := exists_bounded_velocities hu hi hm he
  let W := fun a => v a * R a
  let Q := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix s id
  refine ⟨W,Q,(N.samples_iff hu hx hv hc hz).mpr (fun i hi j => hr i hi _ ?_),?_⟩
  · filter_upwards [h] with a h
    exact ⟨⟨(R a).col j,rfl⟩,fun l => h.2.2 l j⟩
  filter_upwards [h,hA] with a h hA
  refine ⟨?_,?_,?_⟩
  · rw [show W a = v a * R a from rfl,← Matrix.mul_assoc,hA,Matrix.zero_mul]
  · change ((1 : Matrix (Fin n) (Fin n) ℂ) * (P a * W a)).submatrix s id = 1
    rw [Matrix.one_mul]
    exact h.2.1
  change (v a * R a).mulVecLin.range = _
  have hs : Function.Surjective (R a).mulVecLin := LinearMap.injective_iff_surjective.mp
    (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h.1)))
  rw [Matrix.mulVecLin_mul,LinearMap.range_comp,LinearMap.range_eq_top.mpr hs,Submodule.map_top]

end
end ZilberPink.Precision.Locus.MaximalSystem
