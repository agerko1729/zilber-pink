import ZilberPink.DyadicPullLoop
import ZilberPink.GaloisFunctionTransfer
import ZilberPink.GaloisMarkCharacter

/-! A dominant arithmetic substitution preserves and reflects finite character orbit in every rank. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine Fuchsian Trace
namespace PlaneFunction

variable {P Q : Finset ℂ} (F : PlaneFunction P Q) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
  (hq : ∀ t ∈ Q, IsAlgebraic ℚ t) (hF : F.Algebraic) {x : punctured P} (hx : IsAlgebraic ℚ x.val)

include hF hx in
theorem algebraic_image : IsAlgebraic ℚ (F.map x).val := by
  have he (p : Polynomial ℂ) (h : ∀ k, IsAlgebraic ℚ (p.coeff k)) (σ : ArithmeticAut) :
      σ (p.eval x.val) = p.eval x.val := by
    simp only [Polynomial.eval_eq_sum_range,map_sum,map_mul,map_pow,σ.fix hx]
    exact Finset.sum_congr rfl fun i _ => by rw [σ.fix (h i)]
  apply algebraic_of_finite_orbit
  refine (finite_singleton (F.map x).val).subset ?_
  rintro _ ⟨σ,rfl⟩
  change σ (F.a.eval x.val / F.b.eval x.val) = F.a.eval x.val / F.b.eval x.val
  rw [map_div₀,he _ hF.1,he _ hF.2]

include hp hq hF hx in
theorem substitution_iff {r : ℕ} (V : Variation (model Q) r) (hd : DenseRange F.substitution.onModel)
    {y : punctured Q} (hy : IsAlgebraic ℚ y.val) :
    Stable (character (V.pullback F.substitution.regular) x) ↔ Stable (character V y) := by
  rw [pull_character]
  have hz := F.algebraic_image hF hx
  constructor
  · intro hh
    obtain ⟨k,hk,h⟩ := F.powers_lift x hd
    have hi : Stable (fun a => character V (F.map x) (a^k)) := by
      filter_upwards [F.eventually_fixed hF,eventually_in_baseAut hp hx,hh] with g h₁ h₂ h₃ τ he a
      let σ : baseAut x := ⟨τ.val,h₂ _ he⟩
      obtain ⟨b,hb⟩ := h a
      rw [←map_pow,←hb,←F.natural σ τ rfl (h₁ _ he)]
      exact h₃ σ he b
    exact stable_character_change V (stable_of_power V _ hq hz hk hi) hq hz y
  intro hh
  have hi := stable_character_change V hh hq hy (F.map x)
  have ha := pull_stable (F:=F) (x:=x) rfl hF hi hq hz
  simpa only [completedTo,loopsTo_rfl,completed] using ha

end PlaneFunction

end
end ZilberPink.RiemannCover
