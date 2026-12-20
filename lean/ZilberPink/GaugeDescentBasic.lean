import ZilberPink.GaugeDescentCover
import ZilberPink.PeriodRationalProjection

/-!
# Specializing an arithmetic orbit in a countable family of constructible tests
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace GaugeDescent

open AffineTest MvPolynomial
variable {B : ModelObj} (h : B.M.StableOverAlgebraics) (x : B.X) {I ι : Type} [Countable ι]
  (v : B.X → I → ℂ) (S : ι → Set (I → ℂ))

theorem specialize_tests (hv : ∀ p : Poly I, IsClosed {z | eval (v z) p = 0})
    (ht : ∀ i, Test (S i)) (hc : ∀ σ : ArithmeticAut, ∃ i, v (h.act σ x) ∈ S i) :
    ∃ (σ : ArithmeticAut) (i : ι) (z : B.X), B.M.AlgebraicPoint z ∧ v (h.act σ x) ∈ S i ∧ v z ∈ S i := by
  classical
  choose F hF using fun i => (ht i).basic
  let J := Σ i, ↥(F i)
  let D (j : J) := {z | ∀ k, eval (v z) (j.2.val.g k) = 0}
  let E (j : J) := {z | eval (v z) j.2.val.f = 0}
  have hD (j) : IsClosed (D j) := by
    unfold D
    rw [setOf_forall]
    exact isClosed_iInter fun _ => hv _
  have he (σ) : ∃ j, h.act σ x ∈ D j \ E j := by
    obtain ⟨i,hi⟩ := hc σ
    obtain ⟨C,hC,hh⟩ := (hF i _).mp hi
    exact ⟨⟨i,⟨C,hC⟩⟩,hh⟩
  obtain ⟨σ,⟨i,C,hC⟩,z,hz,hs,hv'⟩ := specialize_cover h x D E hD (fun _ => hv _) he
  exact ⟨σ,i,z,hz,(hF i _).mpr ⟨C,hC,hs⟩,(hF i _).mpr ⟨C,hC,hv'⟩⟩

end GaugeDescent
end
end ZilberPink.Coordinates
