import ZilberPink.FAProjector

/-!
# Continuous projections from continuous filtration frames
-/

namespace ZilberPink.Coordinates.FixedPart

open Matrix SplitAnalytic Filter
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {T : Type*} [TopologicalSpace T] {F H : T → Mat r} {x : T}

theorem continuousAt_projector (hf : ContinuousAt F x)
    (he : ∀ᶠ t in 𝓝 x, (F t).det ≠ 0 ∧ ∀ q, step a (F t) q = step a (H t) q)
    (hh : ∀ᶠ t in 𝓝 x, Polarized w a Q (H t)) (p : ℤ) :
    ContinuousAt (fun t => projector a (H t) p) x := by
  let D := fun B : Mat r => adapted a p (H x) (B * (F x)⁻¹)
  let A := D ∘ F
  have hd : Continuous D := by
    apply continuous_matrix
    intro i j
    by_cases h : p ≤ a j
    · simp only [D, adapted, if_pos h]
      fun_prop
    · simp only [D, adapted, if_neg h]
      fun_prop
  have ha : ContinuousAt A x := hd.continuousAt.comp hf
  have hn : (A x).det ≠ 0 := by
    rw [show A x = adapted a p (H x) (F x * (F x)⁻¹) from rfl,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr he.self_of_nhds.1), adapted_one]
    exact hh.self_of_nhds.basis
  have hi : ContinuousAt Inv.inv (A x) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hn
  have h : ContinuousAt (fun t => op a (A t) (above p)) x :=
    (ha.mul continuousAt_const).mul (hi.comp ha)
  apply h.congr_of_eventuallyEq
  filter_upwards [he, hh, (continuous_id.matrix_det.continuousAt.comp ha).eventually_ne hn] with t ht hp hn
  have hc : projector a (H t) p * A t = A t * diagonal (fun j => above p (a j)) :=
    adapted_columns a p _ _ _ _ hh.self_of_nhds hp he.self_of_nhds.1 he.self_of_nhds.2 ht.2
  change (A t).det ≠ 0 at hn
  rw [op, ← hc, mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn), mul_one]

theorem continuousAt_mulVec {v : T → Vec r} (hf : ContinuousAt F x) (hv : ContinuousAt v x) :
    ContinuousAt (fun t => (F t).mulVec (v t)) x := by
  have h : Continuous (fun b : Mat r × Vec r => b.1.mulVec b.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact h.continuousAt.comp (hf.prodMk hv)

end ZilberPink.Coordinates.FixedPart
