import ZilberPink.FirstMonodromyDirections

/-! The kernel of the differential of a finite tuple of framed monodromy matrices. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open Coordinates Filter PathCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {r : ℕ}
    {P : Finset ℂ} {x : punctured P} {S : Set (Path x x)} {A : Z × ℂ → Mat r} {L : Z → Mat r} {a : Z}

def loopTuple (S : Set (Path x x)) (A : Z × ℂ → Mat r) (L : Z → Mat r) (a : Z) (γ : S) :=
  framedReturn A γ.val L a

theorem analytic_loopTuple [Fintype S] (ha : ∀ z ∉ P, AnalyticAt ℂ A (a,z))
    (hl : AnalyticAt ℂ L a) (hd : (L a).det ≠ 0) : AnalyticAt ℂ (loopTuple S A L) a :=
  analyticAt_pi_iff.mpr fun γ => analytic_framedReturn γ.val (fun s => ha _ (γ.val s).property) hl hd

theorem mem_ker_loopTuple [Fintype S] (ha : AnalyticAt ℂ (loopTuple S A L) a) (v : Z) :
    v ∈ (fderiv ℂ (loopTuple S A L) a).toLinearMap.ker ↔
      ∀ γ ∈ S, fderiv ℂ (framedReturn A γ L) a v = 0 := by
  have ht := ha.differentiableAt.hasFDerivAt
  have he (γ : S) : fderiv ℂ (framedReturn A γ.val L) a v = fderiv ℂ (loopTuple S A L) a v γ := by
    let p : (S → Mat r) →L[ℂ] Mat r := ContinuousLinearMap.proj γ
    change fderiv ℂ (p ∘ loopTuple S A L) a v = _
    exact congrArg (fun f : Z →L[ℂ] Mat r => f v) (p.hasFDerivAt.comp a ht).fderiv
  change fderiv ℂ (loopTuple S A L) a v = 0 ↔ _
  constructor
  · intro h γ hγ
    exact (he ⟨γ,hγ⟩).trans (congrFun h ⟨γ,hγ⟩)
  intro h
  funext γ
  exact (he γ).symm.trans (h γ.val γ.property)

theorem LoopTests.kernel [Fintype S] (hS : LoopTests P x S) (ha : ∀ z ∉ P, AnalyticAt ℂ A (a,z))
    (hl : AnalyticAt ℂ L a) (hd : (L a).det ≠ 0) (v : Z) :
    v ∈ (fderiv ℂ (loopTuple S A L) a).toLinearMap.ker ↔
      Framed P (fun z => A (a,z)) (fun z => fderiv ℂ A (a,z) (v,0)) x.val (fderiv ℂ L a v * (L a)⁻¹) := by
  exact (mem_ker_loopTuple (analytic_loopTuple ha hl hd) v).trans (hS.directions ha hl hd v).symm

end
end ZilberPink.Fuchsian.Infinitesimal
