import ZilberPink.YAProfinite
import ZilberPink.YACongruence

/-!
# Recovering the original dyadic character on the whole completion

Agreement at all ordinary words extends by continuity.
Thus the finite orbit argument applies to the trace of
the initial representation, without identifying it with
the trace of the left regular representation.
-/

namespace ZilberPink.Trace

variable {W : Type} [Group W] {r : ℕ} (ρ : W →* Matrix (Fin r) (Fin r) ℤ)

private noncomputable def unmarkedDyadic : Pointed W (Fin r) ℤ_[2] :=
  ⟨(Int.castRingHom ℤ_[2]).mapMatrix.toMonoidHom.comp ρ,0⟩

noncomputable def completedMatrices : Completion W →* Matrix (Fin r) (Fin r) ℤ_[2] :=
  (exists_completed (unmarkedDyadic ρ)).choose.P

theorem completedMatrices_continuous : Continuous (completedMatrices ρ) :=
  (exists_completed (unmarkedDyadic ρ)).choose_spec.1

theorem completedMatrices_eta (a : W) : completedMatrices ρ (eta W a) = (ρ a).map (Int.castRingHom ℤ_[2]) :=
  DFunLike.congr_fun (exists_completed (unmarkedDyadic ρ)).choose_spec.2.1 a

noncomputable def dyadicCharacter (a : Completion W) : ℤ_[2] := (completedMatrices ρ a).trace

theorem dyadicCharacter_eta (a : W) : dyadicCharacter ρ (eta W a) = ((ρ a).trace : ℤ_[2]) := by
  rw [dyadicCharacter,completedMatrices_eta]
  change (∑ i, (ρ a i i : ℤ_[2])) = (↑(∑ i, ρ a i i) : ℤ_[2])
  rw [Int.cast_sum]

theorem dyadicCharacter_continuous : Continuous (dyadicCharacter ρ) := by
  change Continuous (fun a => ∑ i, completedMatrices ρ a i i)
  exact continuous_finsetSum _ (fun i _ => (completedMatrices_continuous ρ).matrix_elem i i)

namespace Markings

variable {H D T Γ : Type} [Group Γ] [Fintype D] [DecidableEq D] [Fintype T]
    (P : Markings W (Completion W) H D T Γ) (x : P.State) (hι : P.ι = eta W)
    (he : ∀ a, coefficient (P.ordinary x) P.e a = ((ρ a).trace : ℤ_[2]))

include hι he

theorem coefficient_eq_dyadicCharacter : coefficient x.full P.e = dyadicCharacter ρ := by
  have hc : Continuous (coefficient x.full P.e) := by
    change Continuous (fun a => ∑ i, x.full.row i * x.full.P a i P.e)
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (x.continuous.matrix_elem i P.e))
  apply (dense_eta W).equalizer hc (dyadicCharacter_continuous ρ)
  funext a
  change coefficient x.full P.e (eta W a) = dyadicCharacter ρ (eta W a)
  rw [dyadicCharacter_eta,← hι]
  exact he a

theorem finite_dyadic_orbit_of_precision (S : Subgroup Γ) [S.FiniteIndex] (hS : S ≤ P.kernel)
    (h : ∀ n, ∃ m ≥ n, ∀ g : S, P.level m ((⟨g.val,hS g.property⟩ : P.kernel) • x) = P.level m x) :
    (Set.range (fun g : Γ => dyadicCharacter ρ ∘ P.α g⁻¹)).Finite := by
  rw [← coefficient_eq_dyadicCharacter ρ P x hι he]
  exact P.finite_orbit_of_precision x S hS h

end Markings
end ZilberPink.Trace
