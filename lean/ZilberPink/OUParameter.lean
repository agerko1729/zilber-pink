import ZilberPink.OURational

/-!
# Rational equations depending on the line parameter

Adjoin the parameter as one more coordinate, with initial
value zero and derivative one in both systems.
-/

namespace ZilberPink.OrbitDescent.Jet

open MvPolynomial Filter
open scoped Topology

variable {I : Type*}

def withParameter (x : ℂ → I → ℂ) (z : ℂ) : Option I → ℂ
  | none => z
  | some i => x z i

variable {x y : ℂ → I → ℂ} {σ : ℂ ≃+* ℂ}

theorem conjugateODE_withParameter
    (hx : ∀ i, AnalyticAt ℂ (fun z => x z i) 0)
    (hy : ∀ i, AnalyticAt ℂ (fun z => y z i) 0)
    (h₀ : ∀ i, σ (x 0 i) = y 0 i)
    (he : ∀ i, ∃ p q : MvPolynomial (Option I) ℂ, eval (withParameter x 0) q ≠ 0 ∧
      (deriv (fun z => x z i) =ᶠ[𝓝 0]
        fun z => eval (withParameter x z) p / eval (withParameter x z) q) ∧
      (deriv (fun z => y z i) =ᶠ[𝓝 0]
        fun z => eval (withParameter y z) (p.map σ.toRingHom) /
          eval (withParameter y z) (q.map σ.toRingHom))) :
    ConjugateODE σ (withParameter x) (withParameter y) := by
  have hs : ∀ i, σ (withParameter x 0 i) = withParameter y 0 i := by
    rintro (_|i)
    · exact map_zero σ
    · exact h₀ i
  refine ⟨?_, ?_, hs, ?_⟩
  · rintro (_|i)
    · exact analyticAt_id
    · exact hx i
  · rintro (_|i)
    · exact analyticAt_id
    · exact hy i
  rintro (_|i)
  · exact (RationalPair.const (σ := σ) (x := withParameter x) (y := withParameter y) 1).congr
      (.of_forall fun _ => by simp [withParameter]) (.of_forall fun _ => by simp [withParameter])
  · obtain ⟨p,q,hq,hx',hy'⟩ := he i
    exact (RationalPair.ratio hs p q hq).congr hx'.symm hy'.symm

end ZilberPink.OrbitDescent.Jet
