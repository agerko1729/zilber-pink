import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import ZilberPink.Conjugation
import ZilberPink.PeriodZero

/-!
# Transport of point-group dimension tests

A change of marking acts on arcs by a constant rational matrix
conjugation. The same conjugation acts on their tangents.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology
variable {r : ℕ}

namespace RationalChange

variable (e : RationalChange r)

theorem act_entry (T : Mat r) (i j : Fin r) :
    e.act T i j = ∑ k, (∑ t, e.l i t * T t k) * e.v k j := rfl

theorem maps_lie {S U : Set (Mat r)} (h : Set.MapsTo e.act S U) :
    Set.MapsTo e.act (lie S) (lie U) := by
  rintro x ⟨f, h0, hmem, hf⟩
  refine ⟨fun t => e.act (f t), ?_, hmem.mono (fun _ ht => h ht), ?_⟩
  · exact (congrArg e.act h0).trans e.act_one
  · intro i j
    simp only [act_entry]
    constructor
    · refine Finset.analyticAt_fun_sum _ (fun k _ => ?_)
      apply AnalyticAt.mul _ analyticAt_const
      exact Finset.analyticAt_fun_sum _ (fun t _ => analyticAt_const.mul (hf t k).1)
    · apply HasDerivAt.deriv
      refine HasDerivAt.fun_sum (fun k _ => ?_)
      apply HasDerivAt.mul_const
      refine HasDerivAt.fun_sum (fun t _ => ?_)
      apply HasDerivAt.const_mul
      rw [← (hf t k).2]
      exact (hf t k).1.differentiableAt.hasDerivAt

theorem act_sum {k : ℕ} (c : Vec k) (X : Fin k → Mat r) :
    e.act (∑ i, c i • X i) = ∑ i, c i • e.act (X i) := by
  simp [act, Finset.mul_sum, Finset.sum_mul]

/-- Only the containment of the *inverse* image of the parabolic
is needed to preserve linear independence modulo it. -/
theorem independentMod_map {S U P Q : Set (Mat r)}
    (hs : Set.MapsTo e.act S U) (hp : Set.MapsTo e.reverse.act Q P) {k : ℕ}
    (h : independentMod k S P) : independentMod k U Q := by
  obtain ⟨X, hX, hi⟩ := h
  refine ⟨fun i => e.act (X i), fun i => hs (hX i), fun c hc => ?_⟩
  apply hi
  have hsum := hp hc
  rwa [← e.act_sum, e.reverse_act] at hsum

variable {w : ℤ} {a b : Fin r → ℤ} {B C : Mat r}

theorem group_rank {k : ℕ} (hm : ∀ p, e.l.mulVec '' piece a B p = piece b C p) :
    independentMod k (lie (pointGroup w a B)) {0} ↔
    independentMod k (lie (pointGroup w b C)) {0} := by
  constructor
  · exact e.independentMod_map (e.maps_lie (e.maps_group hm)) (by
      rintro _ rfl
      simp [act])
  · exact e.reverse.independentMod_map
      (e.reverse.maps_lie (e.reverse.maps_group (fun p => e.reverse_image (hm p)))) (by
        rintro _ rfl
        simp [act])

theorem maps_parabolic (h : ∀ p, e.l.mulVec '' step a B p = step b C p) :
    Set.MapsTo e.act (parabolic a B) (parabolic b C) := by
  intro T hT p v hv
  rw [← h] at hv ⊢
  obtain ⟨u, hu, rfl⟩ := hv
  refine ⟨T.mulVec u, hT p u hu, ?_⟩
  simp only [Matrix.mulVec_mulVec, act]
  rw [mul_assoc, e.vl, mul_one]

theorem domain_rank {k : ℕ} (hm : ∀ p, e.l.mulVec '' piece a B p = piece b C p)
    (hf : ∀ p, e.l.mulVec '' step a B p = step b C p) :
    independentMod k (lie (pointGroup w a B)) (parabolic a B) ↔
    independentMod k (lie (pointGroup w b C)) (parabolic b C) := by
  constructor
  · exact e.independentMod_map (e.maps_lie (e.maps_group hm))
      (e.reverse.maps_parabolic (fun p => e.reverse_image (hf p)))
  · exact e.reverse.independentMod_map
      (e.reverse.maps_lie (e.reverse.maps_group (fun p => e.reverse_image (hm p))))
      (e.maps_parabolic hf)

end RationalChange
end ZilberPink.Coordinates
