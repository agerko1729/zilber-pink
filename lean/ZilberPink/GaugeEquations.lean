import ZilberPink.GaugeDescentClasses
import ZilberPink.PeriodRationalCandidates

/-!
# Constructibility for any number of coefficient equations
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace GaugeDescent

open AffineTest MvPolynomial
variable {I : Type} [Finite I] {J : Type*}
    {f g : J → (I → ℂ) → ℂ}

theorem equations (hf : ∀ j, Expression (f j)) (hg : ∀ j, Expression (g j)) :
    Test {x | ∀ j, f j x = g j x} := by
  choose p hp using fun j => (hf j).sub (hg j)
  obtain ⟨S,hS⟩ := IsNoetherian.noetherian (Ideal.span (range p))
  have he (x : I → ℂ) : (∀ j, f j x = g j x) ↔ ∀ s : S, eval x s.val = 0 := by
    have ha : (∀ j, f j x = g j x) ↔ Ideal.span (range p) ≤ RingHom.ker (MvPolynomial.eval x) := by
      rw [Ideal.span_le,range_subset_iff]
      exact forall_congr' fun j => by change _ ↔ eval x (p j) = 0;rw [← hp,sub_eq_zero]
    rw [ha,← hS,Ideal.span_le]
    exact ⟨fun h s => h s.property,fun h s hs => h ⟨s,hs⟩⟩
  simp_rw [he]
  exact Test.forall' fun s => Test.zero _

end GaugeDescent
end
end ZilberPink.Coordinates
