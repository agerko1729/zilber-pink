import ZilberPink.NAExpansion
import ZilberPink.NFSupport

/-!
# The maximum principle along horizontal curves
-/

namespace ZilberPink.Coordinates.FixedPart.Pencil

open Filter SplitAnalytic
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {D : Pencil w a}
    {Q : Matrix (Fin r) (Fin r) ℚ} {v : Vec r} {f : ℤ → ℂ → Vec r}
    {F H : ℂ → Mat r} {b : ℂ → ℂ}

theorem Good.arc_stationary (hD : D.Good) (hF : ContinuousAt F 0) (h₀ : F 0 = H 0)
    (hflag : ∀ᶠ z in 𝓝 0, (F z).det ≠ 0 ∧ ∀ q, step a (F z) q = step a (H z) q)
    (hpol : ∀ᶠ z in 𝓝 0, Polarized w a Q (H z)) (hv : star v = v) (hn : v ≠ 0)
    (hf : ∀ p ∈ D.edges, AnalyticAt ℂ (f p) 0)
    (hf₀ : ∀ p ∈ D.edges, f p 0 = (projector a (H 0) p).mulVec v)
    (hu : ∀ p ∈ D.edges, ∀ᶠ z in 𝓝 0,
      f p z ∈ step a (H z) p ∧ f p z - f p 0 ∈ columnSpace (H 0) {i | a i < p})
    (ht : ∀ p ∈ D.edges, ∀ᶠ z in 𝓝 0, deriv (f p) z ∈ step a (F z) (p - 1))
    (hb : AnalyticAt ℂ b 0)
    (hm : IsLocalMax (fun z => boundedPower D.e (D.total Q (H z) v) + (b z).re) 0) :
    ∀ᶠ z in 𝓝 0, ∀ p ∈ D.edges, f p z = f p 0 := by
  by_contra hc
  obtain ⟨n, A, R, hn', hA, hR, ht, hex⟩ := hD.arc_expansion hF h₀ hflag hpol hv hn hf hf₀ hu ht hc
  have hc : ContinuousAt (fun t => D.total Q (H t) v) 0 :=
    D.continuousAt_total fun p _ => continuousAt_projector hF hflag hpol p
  exact no_max_power D.e_pos hc (hD _ _ hpol.self_of_nhds v hv hn).1 hb hA hn' hR ht hex hm

end ZilberPink.Coordinates.FixedPart.Pencil
