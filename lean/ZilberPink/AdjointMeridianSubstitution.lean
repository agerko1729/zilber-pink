import ZilberPink.AdjointMeridianLimits
import ZilberPink.AdjointMeridianInner
import ZilberPink.GroupRigidityFixed
import ZilberPink.AdjointTraceTransport
import ZilberPink.ScottOrdinary

/-! Substitution on a geometric profinite group preserves the vanishing of moving invariants. -/

namespace ZilberPink.GroupRigidity

open Set Filter Function Matrix Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open Trace Arithmetic
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m : ℕ}
    {M : ProjectiveModel X m} {V : Variation M r} {hs : M.Smooth} {z : X} (D : V.MonodromySplit hs z)
variable {x : X} (e : MulAut (M.LoopCompletion x)) (he : Continuous e) (f : ℚ_[2] →+* ℂ)

include he in
theorem fixed_zero_dyadic (v : Vec D.s)
    (h : ∀ g : M.Loops x, ((D.moving.variation.dyadicPi x (e (eta _ g))).map f).mulVec v = v) :
    v = 0 := by
  let W := D.moving.variation
  have hc : Continuous (fun g => W.dyadicPi x (e g)) := (dyadic_continuous _).comp he
  have hu (g : M.LoopCompletion x) : ((W.dyadicPi x (e g)).map f).mulVec v = v := by
    refine closure_minimal ?_ ((isClosed_fixed f v).preimage hc) (dense_eta _ g)
    rintro _ ⟨u,rfl⟩
    exact h u
  refine fixed_zero D x v ?_
  rintro _ ⟨γ,rfl⟩
  let g : M.Loops x := .fromPath (.mk γ)
  have hv := hu (e.symm (eta _ g))
  rwa [e.apply_symm_apply,W.map_dyadicPi_eta] at hv

include he in
theorem algebraic_trace_dyadic {n : ℕ} {b : Fin n → M.Loops x} (c : Scott.Circuit b)
    (hr : ∑ i, ((D.moving.variation.dyadicPi x (e (eta _ (b i)))).map f - 1).rank ≤ 2*D.s)
    (hl : ∀ i, ∃ k : ℕ, 0 < k ∧ (D.moving.variation.dyadicPi x (e (eta _ (b i))) ^ k - 1)^D.s = 0)
    (g : M.Loops x) : IsAlgebraic ℚ (f (matrixTrace (D.moving.variation.dyadicPi x) (e (eta _ g)))) := by
  let W := D.moving.variation
  let ρ := f.mapMatrix.toMonoidHom.comp ((W.dyadicPi x).comp (e.toMonoidHom.comp (eta _)))
  have hb (t) : ρ t ∈ D.E.bracketGroup := monodromy_preserves_bracket D x (W.dyadicPi_mem_complex f (e (eta _ t)))
  have hp (i) : ∃ k : ℕ, 0 < k ∧ (ρ (b i)^k - 1)^D.s = 0 := by
    obtain ⟨k,hk,hi⟩ := hl i
    have hh := congrArg f.mapMatrix hi
    simp only [map_pow,map_sub,map_one,map_zero] at hh
    exact ⟨k,hk,hh⟩
  have ht := algebraic_trace_of_powers D c ρ hb (fixed_zero_dyadic D e he f) hr hp g
  change IsAlgebraic ℚ (f (W.dyadicPi x (e (eta _ g))).trace)
  rwa [AddMonoidHom.map_trace]

end
end ZilberPink.GroupRigidity
