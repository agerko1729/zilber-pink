import ZilberPink.BoundaryPositivitySteps
import ZilberPink.FMForm

/-! Strict Hodge positivity on the moving summands, allowing variation of the pairing. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Filter Set Matrix FiniteMonodromy
open scoped Topology
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : Mat r}

def gram (A B : Mat r) := B.transpose * A * B.map (starRingEnd ℂ)

theorem continuous_gram : Continuous (fun z : Mat r × Mat r => gram z.1 z.2) := by
  unfold gram
  apply Continuous.matrix_mul
  · exact continuous_snd.matrix_transpose.matrix_mul continuous_fst
  apply continuous_matrix
  intro i j
  simp only [Matrix.map_apply]
  fun_prop

def score (w p : ℤ) (A : Mat r) (u : Vec r) :=
  (Complex.I^(2*p-w) * dotProduct u (A.mulVec (star u))).re

theorem score_gram (w p : ℤ) (B : Mat r) (u : Vec r) :
    score w p (gram (Q.map (algebraMap ℚ ℂ)) B) u = energy w p Q (B.mulVec u) := by
  rw [score,gram,←mulVec_mulVec,←mulVec_mulVec,dotProduct_transpose_mulVec,dotProduct_comm,
    star_apply,energy,pairing_eq_dotProduct]

private theorem eventually_unit (h : Polarized w a Q H) (p : ℤ) :
    ∀ᶠ A in 𝓝 (gram (Q.map (algebraMap ℚ ℂ)) H), ∀ u : Vec r, ‖u‖ = 1 →
      (∀ i, a i ≠ p → u i = 0) → 0 < score w p A u := by
  have hc : Continuous (fun x : Mat r × Vec r => score w p x.1 x.2) :=
    Complex.continuous_re.comp (continuous_const.mul
      (continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd.star)))
  let K := Metric.sphere (0 : Vec r) 1 ∩ {u | ∀ i, a i ≠ p → u i = 0}
  have hk : IsCompact K := by
    apply (isCompact_sphere _ _).inter_right
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const
  have ht : ∀ᶠ A in 𝓝 (gram (Q.map (algebraMap ℚ ℂ)) H), ∀ u ∈ K, 0 < score w p A u := by
    apply hk.eventually_forall_of_forall_eventually
    rintro u ⟨hu,hs⟩
    have hn : H.mulVec u ≠ 0 := by
      intro he
      have hz := congrArg (H⁻¹).mulVec he
      rw [mulVec_mulVec,H.nonsing_inv_mul (isUnit_iff_ne_zero.mpr h.basis),one_mulVec,mulVec_zero] at hz
      simp [hz] at hu
    have hp : 0 < score w p (gram (Q.map (algebraMap ℚ ℂ)) H) u := by
      rw [score_gram]
      exact h.positive _ _ ⟨u,hs,rfl⟩ hn
    exact hc.continuousAt.eventually (lt_mem_nhds hp)
  exact ht.mono fun A hA u hu hs => hA u ⟨by simpa using hu,hs⟩

theorem eventually_positive (h : Polarized w a Q H) :
    ∀ᶠ A in 𝓝 (gram (Q.map (algebraMap ℚ ℂ)) H), ∀ (R : Matrix (Fin r) (Fin r) ℚ) (B : Mat r),
      gram (R.map (algebraMap ℚ ℂ)) B = A → ∀ p v, v ∈ piece a B p → v ≠ 0 → 0 < energy w p R v := by
  have ht := eventually_all.mpr fun i : Fin r => eventually_unit h (a i)
  filter_upwards [ht] with A hA R B he p v hv hn
  obtain ⟨u,hu,rfl⟩ := hv
  have hu' : u ≠ 0 := by intro he;exact hn (by rw [he,mulVec_zero])
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu'
  have hp : a i = p := by by_contra hh;exact hi (hu i hh)
  let t := (‖u‖:ℂ)⁻¹ • u
  have ht : ‖t‖ = 1 := by simp [t,norm_smul,norm_ne_zero_iff.mpr hu']
  have hs : ∀ j, a j ≠ a i → t j = 0 := by
    intro j hj
    simp [t,hu j (hp ▸ hj)]
  have hl := hA i t ht hs
  rw [hp,←he,score_gram,show t = _ from rfl,mulVec_smul,energy_smul] at hl
  exact pos_of_mul_pos_right hl (sq_nonneg _)

end
end ZilberPink.Coordinates.BoundaryPositivity
