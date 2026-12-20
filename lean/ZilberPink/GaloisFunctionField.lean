import ZilberPink.GaloisFunctionRational
import ZilberPink.RiemannArithmeticGalois

/-! A fixed algebraic rational function and finitely many marks are defined over a common open Galois subgroup. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

theorem eventually_fixes {z : ℂ} (hz : IsAlgebraic ℚ z) :
    ∀ᶠ g in 𝓝 (1 : GalQ), ∀ σ : ℂ ≃+* ℂ, Extends σ g → σ z = z := by
  let u : Kbar := ⟨z,mem_algebraicClosure_iff.mpr hz⟩
  filter_upwards [galois_eventually_eq u 1] with g hg σ he
  exact (he u).trans (congrArg Subtype.val hg)

theorem eventually_in_baseAut {P : Finset ℂ} {x : punctured P}
    (hp : ∀ z ∈ P, IsAlgebraic ℚ z) (hx : IsAlgebraic ℚ x.val) :
    ∀ᶠ g in 𝓝 (1 : GalQ), ∀ σ : ℂ ≃+* ℂ, Extends σ g → σ ∈ baseAut x := by
  have h := (eventually_all_finite P.finite_toSet).mpr fun z hz => eventually_fixes (hp z hz)
  filter_upwards [h,eventually_fixes hx] with g hg h' σ he
  refine ⟨h' σ he,fun z => ⟨fun hz => (hg z hz σ he).symm ▸ hz,fun hz => ?_⟩⟩
  exact σ.injective (hg (σ z) hz σ he) ▸ hz

theorem eventually_eval {p : Polynomial ℂ} (hp : ∀ i, IsAlgebraic ℚ (p.coeff i)) :
    ∀ᶠ g in 𝓝 (1 : GalQ), ∀ σ : ℂ ≃+* ℂ, Extends σ g → ∀ z, p.eval (σ z) = σ (p.eval z) := by
  have h := (eventually_all_finite (Finset.range (p.natDegree+1)).finite_toSet).mpr
    fun i _ => eventually_fixes (hp i)
  filter_upwards [h] with g hg σ he z
  simp only [Polynomial.eval_eq_sum_range,map_sum,map_mul,map_pow]
  exact Finset.sum_congr rfl fun i hi => by rw [hg i hi σ he]

namespace PlaneFunction

variable {P Q : Finset ℂ} (F : PlaneFunction P Q)

def Algebraic : Prop := (∀ i, IsAlgebraic ℚ (F.a.coeff i)) ∧ ∀ i, IsAlgebraic ℚ (F.b.coeff i)

theorem eventually_fixed (h : F.Algebraic) :
    ∀ᶠ g in 𝓝 (1 : GalQ), ∀ σ : ℂ ≃+* ℂ, Extends σ g → F.Fixed σ := by
  filter_upwards [eventually_eval h.1,eventually_eval h.2] with g h₁ h₂ σ he
  exact ⟨h₁ σ he,h₂ σ he⟩

end PlaneFunction

end
end ZilberPink.RiemannCover
