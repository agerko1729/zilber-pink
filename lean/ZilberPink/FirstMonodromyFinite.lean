import ZilberPink.FirstMonodromyActual
import ZilberPink.FirstMonodromyGenerators

/-! A fixed finite family of loop matrices suffices for analytic
deformations of any rank on the punctured plane. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open Coordinates Filter PathCover Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

def LoopTests (P : Finset ℂ) (x : punctured P) (S : Set (Path x x)) : Prop :=
  ∀ (r : ℕ) (A : ℂ × ℂ → Mat r) (L : ℂ → Mat r) (a : ℂ),
    (∀ z ∉ P, AnalyticAt ℂ A (a,z)) → AnalyticAt ℂ L a → (L a).det ≠ 0 →
    (Framed P (fun z => A (a,z)) (parameterDerivative A a) x.val (deriv L a * (L a)⁻¹) ↔
      ∀ γ ∈ S, HasDerivAt (framedReturn A γ L) 0 a)

theorem tests_univ (P : Finset ℂ) (x : punctured P) : LoopTests P x Set.univ := by
  intro r A L a ha hl hd
  simpa only [Set.mem_univ,forall_true_left] using framed_iff_derivative ha hl hd x

theorem Generates.tests {P : Finset ℂ} {x : punctured P} {S : Set (Path x x)} (h : Generates S) :
    LoopTests P x S := by
  intro r A L a ha hl hd
  have hm : AnalyticOnNhd ℂ (fun z => A (a,z)) (punctured P) := fun z hz =>
    (ha z hz).comp (analyticAt_const.prod analyticAt_id)
  have hb : AnalyticOnNhd ℂ (parameterDerivative A a) (punctured P) := fun z hz => analytic_parameterDerivative (ha z hz)
  rw [framed_iff_loopCriterion hm hb,loopCriterion_iff_fixed hm hb,h.fixed]
  exact forall_congr' fun γ => imp_congr_right fun _ => (derivative_eq_zero_iff_fixed ha hl hd γ hm hb).symm

theorem exists_finite_tests (P : Finset ℂ) (x : punctured P) :
    ∃ S : Set (Path x x), S.Finite ∧ LoopTests P x S := by
  obtain ⟨S,hS,hs⟩ := exists_generating_loops P x
  exact ⟨S,hS,hs.tests⟩

end
end ZilberPink.Fuchsian.Infinitesimal
