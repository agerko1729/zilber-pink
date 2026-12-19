import ZilberPink.ACQDisk

/-!
# Arithmetic comparison of markings on two punctured disks

State the comparison for arbitrary converging ultrafilters
of parameters. The marking, initially allowed to vary, is
an integral isometry giving coincidence of the two lifted
flags. The logarithmic coordinates use the principal branch.
-/

namespace ZilberPink.Coordinates.LogPair

open HodgeMinors Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M d} {r s : ℝ} {f g : ℂ → X} {x : X} {P P' : RationalChange d}

def Rigid (D : V.LogDisk 0 r f x P) (E : V.LogDisk 0 s g x P') : Prop :=
  ∀ {I : Type} (l : Ultrafilter I) (t v : I → ℂ) (e : I → RationalChange d),
    Tendsto t (l : Filter I) (𝓝[≠] 0) → Tendsto v (l : Filter I) (𝓝[≠] 0) →
    (∀ᶠ i in (l : Filter I), e i ∈ integralFlagTransports V.label (V.Q x) (V.Q x)
      (D.frame (t i) (logCoord (t i))) (E.frame (v i) (logCoord (v i)))) →
    ∃ e₀ : RationalChange d, ∃ c : ℚ, ∃ C : ℝ, 0 < c ∧ e₀.l * D.N = (c:ℂ) • (E.N * e₀.l) ∧
      ∀ᶠ i in (l : Filter I), e i = e₀ ∧ ‖logCoord (v i) - (c:ℂ)*logCoord (t i)‖ ≤ C

def Rigidity (V : Variation M d) (x : X) : Prop :=
  ∀ {r s : ℝ} {f g : ℂ → X} {P P' : RationalChange d}
    {D : V.LogDisk 0 r f x P} {E : V.LogDisk 0 s g x P'} {H H' : ℂ → Mat d},
    D.Lift H → E.Lift H' → D.N ≠ 0 → E.N ≠ 0 → Rigid D E

end ZilberPink.Coordinates.LogPair
