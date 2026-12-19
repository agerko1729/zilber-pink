import ZilberPink.OGChange

/-!
# Comparing two analytic subbundles of the same rank
-/

namespace ZilberPink.OrbitDescent.Jet

open Filter Matrix
open scoped Topology

variable {d r h : ℕ} {B C : LocalFrame d r h}

structure RegularFrame (B : LocalFrame d r h) : Prop where
  entries : ∀ i j, AnalyticAt ℂ (fun x => B x i j) 0
  independent : LinearIndependent ℂ (B 0).col

theorem RegularFrame.nearby (hb : RegularFrame B) :
    ∀ᶠ x in 𝓝 0, LinearIndependent ℂ (B x).col := by
  have ht : Tendsto (fun x => (B x).col) (𝓝 0) (𝓝 (B 0).col) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => (hb.entries i j).continuousAt
  exact ht.eventually hb.independent.eventually

theorem equal_of_jets {A : Matrix (Fin r) (Fin r) ℂ} (ha : A.det ≠ 0)
    (hb : RegularFrame B) (hc : RegularFrame C)
    (hjet : ∀ v l, (spaceAt B v l).map (copyAction (Fin l) A) ≤ spaceAt C v l) :
    ∀ᶠ x in 𝓝 0, (B x).mulVecLin.range.map A.mulVecLin = (C x).mulVecLin.range := by
  have ht := (inclusion_iff_jets A hb.entries hc.entries hc.independent).mpr hjet
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have he := congrArg (A⁻¹).mulVec hxy
    simpa only [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha), one_mulVec] using he
  filter_upwards [ht, hb.nearby, hc.nearby] with x hx hbx hcx
  apply Submodule.eq_of_le_of_finrank_eq hx
  rw [range_mulVecLin, range_mulVecLin, Submodule.map_span, ← Set.range_comp,
    finrank_span_eq_card (hbx.map' A.mulVecLin (LinearMap.ker_eq_bot.mpr hinj)),
    finrank_span_eq_card hcx]

end ZilberPink.OrbitDescent.Jet
