import ZilberPink.ZLMax
import ZilberPink.SampleCorrection

/-!
# Sampling all low differentials from the implicit equations

At a moderate point with a representative with gap in its residue,
test the velocities just on the constrained rows of a maximal
system at the representative. Negligible residuals for these rows
are necessary and sufficient for the simultaneous sampling condition.
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates MvPolynomial Separation
noncomputable section

variable {n k : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x z : ℕ → Vec n}
    {v : ℕ → Matrix (Fin n) (Fin k) ℂ}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hx : ∀ i, Moderate L u g (fun a => x a i))
    (hv : ∀ i j, Moderate L u g (fun a => v a i j))
    (hc : ∀ i, Negligible L u g (fun a => x a i - z a i))

include hu hx hv hc in
theorem negligible_polyDiff_sub {f : ℕ → JetRing n} (hf : LowHeight L u f) (j : Fin k) :
    Negligible L u g (fun a => polyDiff (f a) (x a) ((v a).col j) - polyDiff (f a) (z a) ((v a).col j)) := by
  simp only [polyDiff,← Finset.sum_sub_distrib,← sub_mul]
  exact Negligible.sum hu _ fun i _ => ((hf.pderiv hu.2 i).eval hu hx hc).2.mul_moderate hu (hv i j)

namespace MaximalSystem

variable (N : MaximalSystem L u z) (hz : Gap L u g z)

include hu hx hc hz in
theorem moderate_inverse_jac :
    ∀ i j, Moderate L u g (fun a => (atPoint (N.p a) (z a))⁻¹ i j) := by
  let A := fun a => atPoint (N.p a) (z a)
  have hm (i j) : Moderate L u g (fun a => A a i j) := by
    obtain ⟨h,h'⟩ := ((N.low_jac hu.2).entry i j).eval hu hx hc
    simpa only [sub_sub_cancel] using h.sub hu h'.moderate
  have he (a) : eval (z a) (jac (N.p a)).det = (A a).det := (eval (z a)).map_det _
  have hd : ¬Negligible L u g (fun a => (A a).det) := by
    apply not_negligible_of_gap (.of_forall N.det)
    simpa only [he] using hz _ ((N.low_jac hu.2).det hu.2)
  exact moderate_inv hu hm (inv_of_not_negligible hd).2

include hu hx hv hc hz in
theorem samples_iff : Samples L u g x v ↔
    ∀ i ∈ N.s, ∀ j, Negligible L u g (fun a => polyDiff (N.p a i) (x a) ((v a).col j)) := by
  constructor
  · intro h i hi
    apply h.small _ (N.system.low i)
    apply ((N.system.low i).eval hu hx hc).2.congr
    filter_upwards [N.system.zero] with a h
    rw [h i hi,sub_zero]
  intro hr
  refine ⟨hx,hv,fun f hf hn j => ?_⟩
  have h₀ : ∀ᶠ a in (L : Filter ℕ), eval (z a) (f a) = 0 := by
    apply hz f hf
    simpa only [sub_sub_cancel] using hn.sub hu (hf.eval hu hx hc).2
  let A := fun a => atPoint (N.p a) (z a)
  let D : ℕ → Matrix Unit (Fin n) ℂ := fun a _ => gradient (f a) (z a)
  have hd (b i) : Moderate L u g (fun a => D a b i) := by
    obtain ⟨h,h'⟩ := (hf.pderiv hu.2 i).eval hu hx hc
    simpa only [sub_sub_cancel] using h.sub hu h'.moderate
  have hh (i : Fin n) : Negligible L u g (fun a => (D a * (A a)⁻¹) () i * (A a * v a) i j) := by
    by_cases hi : i ∈ N.s
    · have hn' := (hr i hi j).sub hu (negligible_polyDiff_sub hu hx hv hc (N.system.low i) j)
      have hm := moderate_matMul hu hd (N.moderate_inverse_jac hu hx hc hz) () i
      apply hm.mul_negligible hu
      simpa only [sub_sub_cancel] using hn'
    apply (negligible_zero L u g).congr
    filter_upwards [N.derivative_zero hf h₀ i hi] with a h
    rw [eval_lieDerivative,field_value] at h
    change (D a * (A a).adjugate) () i = 0 at h
    rw [Matrix.inv_def,Matrix.mul_smul,Matrix.smul_apply,h,smul_zero,zero_mul]
  have hj : Negligible L u g (fun a => polyDiff (f a) (z a) ((v a).col j)) := by
    apply (Negligible.sum hu Finset.univ (fun i _ => hh i)).congr
    refine .of_forall fun a => ?_
    change (D a * (A a)⁻¹ * (A a * v a)) () j = (D a * v a) () j
    rw [Matrix.mul_assoc,← Matrix.mul_assoc ((A a)⁻¹),
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (N.det a)),Matrix.one_mul]
  simpa only [sub_add_cancel] using (negligible_polyDiff_sub hu hx hv hc hf j).add hu hj

end MaximalSystem
end
end ZilberPink.Precision.Locus
