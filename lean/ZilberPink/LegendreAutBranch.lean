import ZilberPink.LegendreAutTransport

/-!
# Conjugation at the original center

Every complex field automorphism transports the complete Taylor
expansion of a projectively matched period germ to that of
another matched germ. The statement does not require an
algebraic equation or a smooth point on a plane model.
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open MvPolynomial OrbitDescent.Jet PlaneGraph

private theorem zero_transfer {σ : ℂ ≃+* ℂ} {f g : ℂ → ℂ} (ha : AnalyticAt ℂ g 0)
    (hd : ∀ n, σ (iteratedDeriv n f 0) = iteratedDeriv n g 0)
    (he : ∀ᶠ t in 𝓝 0, f t = 0) : ∀ᶠ t in 𝓝 0, g t = 0 := by
  have h : f =ᶠ[𝓝 0] fun _ => 0 := he
  have hh : analyticOrderAt g 0 = ⊤ := by
    by_contra hn
    obtain ⟨n,hn⟩ := ENat.exists_nat_gt hn
    apply hn.not_ge
    refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr fun i _ => ?_
    rw [← hd,h.iteratedDeriv_eq i]
    simp
  exact analyticOrderAt_eq_top.mp hh

private theorem relation_pair (C D : MatchCurve) (σ : ℂ ≃+* ℂ) (p : MvPolynomial (Fin 2) ℂ) :
    RationalPair σ C.state D.state (fun t => eval ![C.z t,C.y t] p)
      (fun t => eval ![D.z t,D.y t] (p.map σ.toRingHom)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using RationalPair.const (σ := σ) (x := C.state) (y := D.state) a
  | add p q ih ih' => simpa only [map_add] using ih.add ih'
  | mul_X p i ih =>
    have hc : RationalPair σ C.state D.state (fun t => ![C.z t,C.y t] i) (fun t => ![D.z t,D.y t] i) :=
      RationalPair.coord (I := MatchCurve.Index) (.inl i)
    simpa using ih.mul hc

theorem Corresponds.conjugate_at_center {x : ℂ} {y : ℂ → ℂ} (h : Corresponds x y)
    (hx : x ∉ twice) (hy : y 0 ∉ twice) (ha : AnalyticAt ℂ y 0) (σ : ℂ ≃+* ℂ) :
    ∃ Y : ℂ → ℂ, AnalyticAt ℂ Y 0 ∧ Y 0 = σ (y 0) ∧ Corresponds (σ x) Y ∧
      (∀ n, iteratedDeriv n Y 0 = σ (iteratedDeriv n y 0)) ∧
      ∀ q : MvPolynomial (Fin 2) ℂ,
        (∀ᶠ t in 𝓝 0, eval ![x+t,y t] q = 0) ↔ ∀ᶠ t in 𝓝 0, eval ![σ x+t,Y t] (q.map σ.toRingHom) = 0 := by
  obtain ⟨T,hd,he⟩ := h
  have hz : AnalyticAt ℂ (fun t : ℂ => x+t) 0 := analyticAt_const.add analyticAt_id
  have hg := (wedge_iff hz ha (by simpa only [add_zero] using hx) hy T).mpr (by simpa only [add_zero] using he)
  let C : MatchCurve := ⟨x,y,hx,hy,ha,T,1,hd,by simp,hg⟩
  obtain ⟨D,hD,h₀,H⟩ := MatchCurve.conjugate_state σ C
  change D.x = σ x at hD
  refine ⟨D.y,D.analytic,h₀,hD ▸ D.corresponds,?_,fun q => ?_⟩
  · have hp : RationalPair σ C.state D.state y D.y := RationalPair.coord (I := MatchCurve.Index) (.inl 1)
    exact fun n => (hp.iterated H n).symm
  rw [← hD]
  have hp := relation_pair C D σ q
  have ht := hp.iterated H
  exact ⟨zero_transfer (hp.analytic H).2 ht,zero_transfer (σ := σ.symm) (hp.analytic H).1
    (fun n => (congrArg σ.symm (ht n).symm).trans (σ.symm_apply_apply _))⟩

end
end ZilberPink.Legendre
