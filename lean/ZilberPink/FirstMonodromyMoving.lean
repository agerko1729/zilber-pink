import ZilberPink.FirstMonodromyKernel
import ZilberPink.FirstMonodromyPreserve

/-! The original analytic tuple tests the framed differential at every
nearby fiber whose labeled punctures remain close to their central values. -/

namespace ZilberPink.Fuchsian.Infinitesimal.MovingTests

open Coordinates Filter PathCover Set
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {r : ℕ}
    {P P' : Finset ℂ} {x : punctured P} {S : Set (Path x x)}
    {A : Z × ℂ → Mat r} {L : Z → Mat r} {a : Z}

theorem analytic [Fintype S] (h : MovingTests P' x S) (ha : ∀ z ∉ P', AnalyticAt ℂ A (a,z))
    (hl : AnalyticAt ℂ L a) (hd : (L a).det ≠ 0) : AnalyticAt ℂ (loopTuple S A L) a := by
  obtain ⟨y,f,_,_,he⟩ := h
  apply analyticAt_pi_iff.mpr
  intro γ
  change AnalyticAt ℂ (framedReturn A γ.val L) a
  rw [← framedReturn_eq_of_path (he γ.val γ.property) A L]
  exact analytic_framedReturn _ (fun s => ha _ (f γ.val s).property) hl hd

theorem kernel [Fintype S] (h : MovingTests P' x S) (ha : ∀ z ∉ P', AnalyticAt ℂ A (a,z))
    (hl : AnalyticAt ℂ L a) (hd : (L a).det ≠ 0) (v : Z) :
    v ∈ (fderiv ℂ (loopTuple S A L) a).toLinearMap.ker ↔
      Framed P' (fun z => A (a,z)) (fun z => fderiv ℂ A (a,z) (v,0)) x.val (fderiv ℂ L a v * (L a)⁻¹) := by
  rw [mem_ker_loopTuple (h.analytic ha hl hd)]
  obtain ⟨y,f,h₀,hg,he⟩ := h
  have ht := hg.tests.directions ha hl hd v
  rw [h₀] at ht
  rw [ht]
  constructor
  · rintro hk η ⟨γ,hγ,rfl⟩
    rw [framedReturn_eq_of_path (he γ hγ) A L]
    exact hk γ hγ
  intro hk γ hγ
  rw [← framedReturn_eq_of_path (he γ hγ) A L]
  exact hk (f γ) (mem_image_of_mem _ hγ)

end
end ZilberPink.Fuchsian.Infinitesimal.MovingTests
