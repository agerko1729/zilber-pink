import ZilberPink.KillingJetCriterion

/-! A uniform finite criterion using only the given moving system. -/

namespace ZilberPink.Fuchsian.FilteredLine

open Coordinates Matrix LineJet AffineLine
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P} {x : ℂ}

def LineJet.Flow.KillingRatios {s : ℕ} {U : Data s} (F : Flow U x) (a : Fin s → ℤ) (l N : ℕ) :=
  OrbitDescent.ListRatios (shortList s l) (F.configuration a (killing U x)⁻¹) N

theorem arithmetic_iff_finite_killing_ratios (D : V.MonodromySplit (smooth P) z) (b : Fin D.s → ℤ)
    (hp : ∀ p ∈ P, IsAlgebraic ℚ p) (hx : x ∉ P) (hq : IsAlgebraic ℚ x) :
    ∃ l N : ℕ, 0 < l ∧ ∀ U, Presents D b U → BoundedFrame P U → RigidAt b U x →
      ∀ F : Flow U x, ((∃ W, Presents D b W ∧ Defined P W) ↔ F.KillingRatios b l N) := by
  obtain ⟨l,hl,ht⟩ := arithmetic_iff_shortRatios D b hp hx hq
  obtain ⟨N,hN⟩ := OrbitDescent.exists_list_bound (Fin D.s) (fun t => Fin (arity b t))
    (copyIndex b) (shortList D.s l)
  refine ⟨l,N,hl,fun U h hb hr F => ?_⟩
  constructor
  · intro he
    have hs := (h.arithmetic_iff_killing_ratios hp hx hq hr F).mp he
    apply (hN _).mpr
    intro σ
    obtain ⟨M,hM,hc⟩ := Flow.ratios_iff.mp hs σ
    exact ⟨M,hM,fun j _ => hc j⟩
  intro he
  have hd := h.killing_det_ne hx
  exact (ht U h hb hr).mpr ⟨F,_,((killing U x).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hd)).ne_zero,
    Flow.shortRatios_iff.mpr ((hN _).mp he)⟩

end
end ZilberPink.Fuchsian.FilteredLine
