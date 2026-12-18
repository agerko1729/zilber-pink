import ZilberPink.CurveInvariants
import ZilberPink.CurveParameter
import ZilberPink.QuotientParameter
import ZilberPink.QuotientRegularDefs

/-!
# Invariant holomorphic functions on a curve quotient

A power of a linearizing parameter has exactly the fibers of
the local quotient map. It gives a coordinate on the quotient.
Removability shows that every invariant holomorphic germ
descends holomorphically in this parameter.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Filter Set ComplexGerms
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)} {A : Set (PolarizedQuotient w a Q Γ)}
  {x : PolarizedQuotient w a Q Γ} {φ : ℂ → PolarizedQuotient w a Q Γ}

theorem regularQuotient_of_curveAction {H : Type} [Group H] [Finite H] (G : CurveAction H)
    (hφ : φ 0 = x) (hc : ContinuousAt φ 0) (hs : ∀ᶠ t in 𝓝 0, φ t ∈ A)
    (hcov : ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ y in 𝓝 x, y ∈ A → ∃ u ∈ U, φ u = y)
    (heq : ∀ᶠ t in 𝓝 ((0 : ℂ), (0 : ℂ)), φ t.1 = φ t.2 ↔ ∃ e, G.act e t.1 = t.2)
    (hah : ∀ v : PolarizedQuotient w a Q Γ → ℂ, FrameHolomorphic A x v ↔ AnalyticAt ℂ (v ∘ φ) 0) :
    RegularQuotient A x 1 := by
  obtain ⟨n, p, hn, hp, h₀, hd, he⟩ := G.exists_invariant_parameter
  let b := fun z => p z ^ n
  have hb : b 0 = 0 := by simp only [b, h₀, zero_pow hn.ne']
  have h := (heq.and he).mono fun _ h => h.1.trans h.2.symm
  obtain ⟨f, g, hfx, hg₀, hg, hf', hg', hi, hj⟩ := exists_quotient_parameter hφ hb hc
    (map_nhds_parameter hn hp h₀ hd) hs hcov h
  have hf : FrameHolomorphic A x f := (hah f).mpr ((hp.pow n).congr hf'.symm)
  have hv (v : PolarizedQuotient w a Q Γ → ℂ) (hv : FrameHolomorphic A x v) :
      AnalyticAt ℂ (v ∘ g) 0 := by
    apply analyticAt_of_comp_parameter hn hp h₀ hd
    exact ((hah v).mp hv).congr (hg'.symm.mono fun _ ht => congrArg v ht)
  let e : ℂ → Vec 1 := fun t _ => t
  let q : Vec 1 →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have hx : x ∈ A := hφ ▸ hs.self_of_nhds
  have hE : AnalyticAt ℂ e (f x) := analyticAt_pi_iff.mpr fun _ => analyticAt_id
  have ht : Tendsto q (𝓝 0) (𝓝 0) := by simpa using q.continuous.tendsto 0
  refine ⟨e ∘ f, g ∘ q, hf.comp hx hE, hg.comp_of_eq q.continuous.continuousAt q.map_zero,
    ?_, hg₀, ?_, hj, fun v h => (hv v h).comp_of_eq (q.analyticAt 0) q.map_zero⟩
  · exact funext fun _ => hfx
  · filter_upwards [ht.eventually hi] with t h
    refine ⟨h.1, funext fun j => ?_⟩
    exact h.2.trans (congrArg t (Subsingleton.elim 0 j))

end ZilberPink.Coordinates.PolarizedQuotient