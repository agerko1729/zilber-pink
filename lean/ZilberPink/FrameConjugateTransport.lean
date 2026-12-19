import ZilberPink.FrameConjugateFrame
import ZilberPink.FrameConjugateCoefficients
import ZilberPink.FrameConjugateMatrix

namespace ZilberPink.FrameConjugate

open Set Function Filter
open scoped Topology
noncomputable section

open FrameTaylor ArithmeticFrame RiemannCover
variable {P Q : Finset ℂ} {n : ℕ} {M : Model P n} {N : Model Q n} {σ : ℂ ≃+* ℂ}
    (c : M.Conjugate σ N) {h : M.IsArithmetic} {G : Type} [Group G] [Finite G] {D : Deck M G}
    (A : Frame D h) {I : Type} [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
    {x y : M.Ω}

theorem jet (hx : IsAlgebraic ℚ (M.π x).val) (b : Bool) (k : ℕ) :
    (frame c A).jet ρ (c.map x) b k = (A.jet ρ x b k).map σ.toRingHom := by
  letI := Fintype.ofFinite G
  ext i j
  change (frame c A).jet ρ (c.map x) b k i j = σ (A.jet ρ x b k i j)
  rw [Frame.jet_sum,Frame.jet_sum,map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_mul,onPermutation,coefficient,coeff_regular c h (A.coefficient_regular _) x hx]

/-- The automorphism acts on the matrix entries and on the endpoints.
There is no assertion that it maps a path continuously. -/
theorem cauchyTransport (hx : IsAlgebraic ℚ (M.π x).val) (hy : IsAlgebraic ℚ (M.π y).val) (d l : ℕ) :
    (frame c A).cauchyTransport ρ (c.map x) (c.map y) d l =
      (A.cauchyTransport ρ x y d l).map σ.toRingHom := by
  unfold Frame.cauchyTransport
  rw [map_transport,c.proj,c.proj,funext (jet c A ρ hx false),funext (jet c A ρ hy true)]

end
end ZilberPink.FrameConjugate
