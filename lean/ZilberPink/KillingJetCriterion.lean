import ZilberPink.KillingJetInverse
import ZilberPink.OrbitTestLine

/-! Scalar tests in the given coordinates, with no auxiliary tensor to find. -/

namespace ZilberPink.Fuchsian.FilteredLine

open Coordinates Matrix LineJet AffineLine Filter
open scoped Matrix Topology
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P} {x : ℂ}
    {D : V.MonodromySplit (smooth P) z} {a : Fin D.s → ℤ} {U : Data D.s}

theorem Presents.germs_iff_killing_ratios (h : Presents D a U) (hp : ∀ p ∈ P, IsAlgebraic ℚ p)
    (hx : x ∉ P) (hq : IsAlgebraic ℚ x) (F : Flow U x) :
    (∀ σ, ∃ M, Germ a U (act U σ) x M) ↔ F.Ratios a (killing U x)⁻¹ := by
  have hd := h.killing_det_ne hx
  constructor
  · intro H
    apply Flow.ratios_iff.mpr
    intro σ
    obtain ⟨G⟩ := exists_flow (A := act U σ) (fun k => (h.1 k).conjugated hp σ) hx
    obtain ⟨M,hM⟩ := H σ
    obtain ⟨hk,he⟩ := F.moves_of_germ G hM (killing U x)⁻¹
    have hb : BracketMap M (bracket U x) (bracket (act U σ) x) := by
      obtain ⟨T,S,rfl,hs⟩ := hM
      exact hs.self_of_nhds.2.2.forward.2
    let Q := (killing U x)⁻¹
    have hv : M * ((killing U x)⁻¹ * Mᵀ) = Q.map σ := by
      rw [killing_inverse hk hb,killing_acted σ U hq]
      exact (EndHodge.map_inv σ.toRingHom hd).symm
    rw [hv] at he
    have ht (t) : OrbitDescent.conjugate σ (F.configuration a Q t) = G.configuration a (Q.map σ) t := by
      rcases t with _|_|⟨j,l⟩
      · exact form_conjugate σ Q
      · exact operation_conjugate σ Q hq
      exact F.flagTensor_conjugate a G (F.ode σ G h.1 hp hx hq) j l
    refine ⟨M,hk,fun t => ?_⟩
    rw [ht]
    exact he t
  intro H
  exact h.germ_of_jointRatios hp hx hq
    ⟨F,_,((killing U x).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hd)).ne_zero,H⟩

theorem Presents.arithmetic_iff_killing_ratios (h : Presents D a U) (hp : ∀ p ∈ P, IsAlgebraic ℚ p)
    (hx : x ∉ P) (hq : IsAlgebraic ℚ x) (hr : RigidAt a U x) (F : Flow U x) :
    (∃ W, Presents D a W ∧ Defined P W) ↔ F.Ratios a (killing U x)⁻¹ :=
  (h.local_arithmetic_iff hp hx hr).trans (h.germs_iff_killing_ratios hp hx hq F)

end
end ZilberPink.Fuchsian.FilteredLine
