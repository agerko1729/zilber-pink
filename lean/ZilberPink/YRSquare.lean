import ZilberPink.YRParameter
import ZilberPink.ASBetti

/-!
# Paired rigidity for the Betti square

Cyclicity ensures that no nonzero projector commuting
with the square loops kills the seed. We identify the
varying copy with the reference space in a flat marking.
The parameter blocks and their lifting and monodromy
properties are hypotheses.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set PairedFlags

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs)

def CommutesLoops (P : Module.End ℂ (Vec B.s)) : Prop :=
  ∀ (γ : Path ((M.segre M).point ⟨z,z⟩) ((M.segre M).point ⟨z,z⟩)) v,
    P ((B.sub.variation.transportChange γ).l.mulVec v) = (B.sub.variation.transportChange γ).l.mulVec (P v)

theorem nonzero_seed_component {P : Module.End ℂ (Vec B.s)} (hp : B.CommutesLoops P)
    (hn : P ≠ 0) : P B.seed ≠ 0 := by
  intro h
  apply hn
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← B.seed_cyclic]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨γ,rfl⟩
  change P ((B.sub.variation.transportChange γ).l.mulVec B.seed) = 0
  rw [hp, h, Matrix.mulVec_zero]

theorem eq_one_of_commutesLoops {D : Module.End ℂ (Vec B.s)} (h : B.CommutesLoops D)
    (hb : D B.seed = B.seed) : D = 1 := by
  by_contra hn
  have he : B.CommutesLoops (D - 1) := by
    intro γ v
    change D ((B.sub.variation.transportChange γ).l.mulVec v) - (B.sub.variation.transportChange γ).l.mulVec v = _
    rw [h, ← Matrix.mulVec_sub]
    rfl
  apply B.nonzero_seed_component he (sub_ne_zero.mpr hn)
  change D B.seed - B.seed = 0
  rw [hb, sub_self]

theorem paired_flag_rigidity {I : Type*} (P : I → Module.End ℂ (Vec B.s))
    (hspan : (⨆ i, (P i).range) = ⊤) (hp : ∀ i, B.CommutesLoops (P i))
    (C : ∀ i, P i ≠ 0 → SuspensionBlock B.s (P i).range (P i B.seed))
    {D D₀ : Module.End ℂ (Vec B.s)} (hb : D₀ B.seed = B.seed)
    (hcoeff : ∀ i, Commute D₀ (P i))
    (A : ∀ i h, (C i h).diagram.Operator D D₀)
    (hgerm : ∀ i h, ∃ x, (C i h).parameter.Preserves (A i h).top x) : D = 1 := by
  have hi : (⨆ i, (P i).range) ≤ (D - 1).ker := by
    refine iSup_le fun i => ?_
    by_cases he : P i = 0
    · rw [he, LinearMap.range_zero]
      exact bot_le
    obtain ⟨x,hx⟩ := hgerm i he
    have h₀ : D₀ (P i B.seed) = P i B.seed :=
      (LinearMap.congr_fun (hcoeff i).eq B.seed).trans (congrArg (P i) hb)
    intro v hv
    change D v - v = 0
    exact sub_eq_zero.mpr ((C i he).fixes (A i he) hx (B.nonzero_seed_component (hp i) he) h₀ hv)
  rw [hspan] at hi
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique hi))

end ZilberPink.Coordinates.Variation.SquareSpan
