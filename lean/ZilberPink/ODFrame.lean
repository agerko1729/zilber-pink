import ZilberPink.ODStable
import ZilberPink.ODStabilizer
import ZilberPink.OWDescent

/-!
# One algebraic marking for a whole configuration

Only the ambient change of basis and a finite sublist of
lines are needed for specialization. The stabilizer of
that sublist controls every remaining line.
-/

namespace ZilberPink.OrbitDescent

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {μ ν : J → Type}
    [∀ j, Fintype (μ j)] [∀ j, DecidableEq (μ j)] [∀ j, Fintype (ν j)]
    (U : ∀ j, Copies ι (μ j) (ν j)) (hu : ∀ j, U j ≠ 0)

include hu

theorem exists_algebraic_frame (h : ConfigurationRatios U) :
    ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧ ∀ j, AlgebraicLine (act A (U j)) := by
  classical
  obtain ⟨s, hs⟩ := finite_move_tests U hu
  let X := fun j : s => U j.val
  obtain ⟨A, ha, hA⟩ := exists_algebraicLine (joined X) (exists_conjugate_move _ (h s))
  let Y := fun j => act A (U j)
  have hy (j : J) : Y j ≠ 0 := act_ne_zero _ A ha (hu j)
  refine ⟨A, ha, fun j => algebraicLine_of_fixed (hy j) fun σ => ?_⟩
  let W := fun j => conjugate σ (Y j)
  obtain ⟨B, hb, hB⟩ := exists_simultaneous_move U hu h σ
  have h₁ (k : J) : LineMoves (U k) (W k) (A.map σ * B) :=
    (hB k).trans ((lineMoves_act A (U k)).map σ)
  have hd : (A.map σ * B).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (map_det_ne_zero σ ha) hb
  have h₂ (k : J) (hk : k ∈ s) : LineMoves (U k) (W k) A := by
    obtain ⟨t, ht, he⟩ := hA.fixed σ
    rw [act_one, ← joined_act] at he
    change joined (fun i : s => Y i.val) = t • conjugate σ (joined (fun i : s => Y i.val)) at he
    have hm : joined (fun i : s => W i.val) = conjugate σ (joined (fun i : s => Y i.val)) :=
      joined_map (fun i : s => Y i.val) σ.toRingEquiv
    rw [← hm] at he
    exact factors_of_joined _ _ (fun i : s => conjugate_ne_zero σ (hy i.val)) t ht he ⟨k, hk⟩
  obtain ⟨t, ht, he⟩ := hs W _ A hd ha h₁ h₂ j
  exact ⟨t, ht, by rw [act_one]; exact he⟩

theorem configurationRatios_iff_algebraic :
    ConfigurationRatios U ↔ ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧ ∀ j, AlgebraicLine (act A (U j)) := by
  refine ⟨exists_algebraic_frame U hu, fun ⟨A, ha, hA⟩ => (configurationRatios_iff_move U hu).mpr ?_⟩
  intro σ
  have hd := map_det_ne_zero σ ha
  refine ⟨(A.map σ)⁻¹ * A, ?_, fun j => ?_⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero ((A.map σ).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hd)).ne_zero ha
  have hh := lineMoves_act A (U j)
  simpa only [one_mul] using (hh.trans ((hA j).fixed σ)).trans ((hh.map σ).symm hd)

end ZilberPink.OrbitDescent
