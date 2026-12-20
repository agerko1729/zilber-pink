import ZilberPink.StrataTubeBasis
import ZilberPink.StrataTubeResidual
import ZilberPink.GaugeGenericTuple

/-!
# Avoidance on the orbit of independent parameters
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension
namespace TubeModel

variable {k n l q d : ℕ} {P : Finset ℂ} {w : ℂ} (D : Envelope P w)

open MvPolynomial
private abbrev K := ↥(algebraicClosure ℚ ℂ)

private theorem meagre_equation {q : MvPolynomial (Fin k) K} (hq : q ≠ 0) :
    IsMeagre {y : Vec k | eval₂ (algebraMap K ℂ) y q = 0} := by
  let p := MvPolynomial.map (algebraMap K ℂ) q
  have hf : AnalyticOnNhd ℂ (fun y : Vec k => MvPolynomial.eval y p) univ :=
    fun y _ => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p
  simp only [eval₂_eq_eval_map]
  change IsMeagre {y : Vec k | eval y p = 0}
  apply IsNowhereDense.isMeagre
  rw [IsNowhereDense,(isClosed_eq p.continuous_eval continuous_const).closure_eq]
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have h := hf.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const
    isPreconnected_univ (mem_univ y) (mem_interior_iff_mem_nhds.mp hy)
  have hz : p = 0 := MvPolynomial.funext fun x => (h (mem_univ x)).trans (map_zero (MvPolynomial.eval x)).symm
  exact hq (MvPolynomial.map_injective _ (algebraMap K ℂ).injective (hz.trans (map_zero _).symm))

theorem meagre_nonconjugate {a : Vec k} (ha : AlgebraicIndependent ℚ a) :
    IsMeagre (range (fun σ : ArithmeticAut => σ ∘ a))ᶜ := by
  let Q := {q : MvPolynomial (Fin k) K // q ≠ 0}
  haveI : Countable (MvPolynomial (Fin k) K) := GaugeDescent.countable_equations
  apply (isMeagre_iUnion (fun q : Q => meagre_equation q.property)).mono
  intro y hy
  by_contra hn
  apply hy
  apply Specialization.exists_arithmeticAut (independent_specializes ha y)
  intro q hq
  have hz : q = 0 := by
    by_contra hh
    exact hn (mem_iUnion_of_mem (⟨q,hh⟩ : Q) hq)
  rw [hz]
  exact MvPolynomial.eval₂_zero ..

theorem exists_good_conjugate (P : Finset ℂ) :
    ∃ (σ : ArithmeticAut) (k : ℕ) (a : Vec k), a ∉ exceptionalCoefficients k ∧
      ∀ t ∈ P, σ t ∈ generated a := by
  obtain ⟨k,b,hb,_,he⟩ := exists_basis_tuple P
  have hm := (meagre_nonconjugate hb).union (exceptionalCoefficients_meagre k)
  obtain ⟨a,_,ha⟩ := not_subset.mp (fun h => not_isMeagre_of_isOpen isOpen_univ univ_nonempty (hm.mono h))
  obtain ⟨σ,rfl⟩ := not_not.mp (fun h => ha (.inl h))
  exact ⟨σ,k,σ ∘ b,fun h => ha (.inr h),fun t ht => act_mem_generated σ b (he ht)⟩


end TubeModel
end
end ZilberPink.Coordinates
