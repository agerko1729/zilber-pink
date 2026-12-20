import ZilberPink.PlaneVariationNative
import ZilberPink.PlaneVariationPole

/-! A logarithmic frame at every end of a variation over a punctured plane. -/

namespace ZilberPink.Coordinates.Variation

open PlaneVariation HodgeMinors Energy.Hermitian Energy.Hermitian.EndCover Filter Matrix
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} (V : Variation M d)
    {P : Finset ℂ} {f : ℂ → X}

structure EndBasis (f : ℂ → X) (q : Pole P) where
  x : X
  T : RationalChange d
  G : V.LogPuncture 0 q.radius.r (f ∘ q.back) x T

theorem exists_endBasis (h : Curve M P f) (q : Pole P) : Nonempty (V.EndBasis f q) := by
  have hf : ∀ t ∈ finiteEnd 0 (2*q.radius.r), M.HolomorphicCurveAt (f ∘ q.back) t := by
    intro t ht
    have hn : t ≠ 0 := by simpa using norm_pos_iff.mp ht.1
    exact (h _ (q.radius.avoid t ht)).comp (q.analytic_back hn)
  obtain ⟨G⟩ := V.exists_logPuncture hf q.radius.pos (by linarith [q.radius.pos]) (.refl _)
  exact ⟨_,_,G⟩

def endBasis (h : Curve M P f) (q : Pole P) : V.EndBasis f q := Classical.choice (V.exists_endBasis h q)

namespace EndBasis

variable {V} {q : Pole P} (E : V.EndBasis f q)

def B : ℂ → Mat d := E.G.diskBasis ∘ q.param

theorem det (z : ℂ) : (E.B z).det ≠ 0 := E.G.diskBasis_det _

theorem connection {z : ℂ} (hz : z ∈ q.region) (hn : z ∉ P) :
    AnalyticAt ℂ (V.localBasis f E.B z) z ∧
      HasDerivAt (V.localBasis f E.B z) (-(deriv q.param z / (turn * q.param z)) • (E.B z * E.G.D.L)) z := by
  apply E.G.local_connection (q.param_analytic hz) (q.param_ne hz hn) (q.param_lt hz)
  exact Eventually.of_forall fun _ => by simp only [Function.comp_apply,q.powerDisk_param,q.back_u]

theorem extension :
    ∃ H : ℂ → Mat d, AnalyticAt ℂ H 0 ∧ (H 0).det ≠ 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ),
      let z := q.back t
      (H t).det ≠ 0 ∧ ∀ l, step V.label (H t) l = step V.label ((E.B z)⁻¹ * V.H (f z) (f z)) l := by
  obtain ⟨F,hF,h₀,h⟩ := E.G.extension
  let a := fun t : ℂ => t / q.scale
  have ha : AnalyticAt ℂ a 0 := analyticAt_id.div analyticAt_const q.scale_ne
  have hz : a 0 = 0 := zero_div _
  have ht : Tendsto a (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h := ha.continuousAt.tendsto
      rw [hz] at h
      exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_ne_zero ht q.scale_ne
  refine ⟨F ∘ a,hF.comp_of_eq ha hz,by simpa only [Function.comp_apply,hz] using h₀,?_⟩
  filter_upwards [ht.eventually h] with t he
  have hu : powerDisk 0 q.radius.r 1 (a t) = t := by
    rw [show a t = q.param (q.back t) from (q.param_back t).symm,q.powerDisk_param,q.u_back]
  simpa only [B,Function.comp_apply,hu,show q.param (q.back t) = a t from q.param_back t] using he

end EndBasis
end
end ZilberPink.Coordinates.Variation
