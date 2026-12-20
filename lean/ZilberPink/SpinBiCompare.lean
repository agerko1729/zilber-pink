import ZilberPink.SpinBiAction
import ZilberPink.SpinBiGraph
import ZilberPink.PermutedSpinNeutral

/-!
# The projected discrepancies of matched summands agree up to a scalar
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
variable {r : ℕ} {I : Type*}

open Matrix Infinitesimal
open scoped Matrix.Norms.Frobenius
variable {δ : ArithmeticDerivation} {x : ℂ} {F : ℂ → Mat r} {N : Mat r} {n : ℕ}

open AffineLine PlaneVariation
variable {P : Finset ℂ} {W : Variation (model P) r} {i : Space P}
    {a b : Fin 3 → ℤ} {H H' : ℂ → Mat 3} {v w : ℂ → Vec 3} {s t : ℂ} {R : RationalChange 3}
    {L T : Block r}

variable {B : ℂ → Mat r}

theorem comparison (hw : W.weight = 0) (ht : ∀ᶠ t in 𝓝 x, L.Good W i a H v t)
    (hs : ∀ᶠ t in 𝓝 x, T.Good W i b H' w t)
    (hF : ∀ᶠ t in 𝓝 x, AtSite W i F t ∧ Sample δ F B t)
    (hD : Neutral L.Q v (L.proj.l ∘ discrepancy δ F B) x)
    (hE : Neutral T.Q w (T.proj.l ∘ discrepancy δ F B) x)
    (he : Cross.Similarity L.Q T.Q R) (hm : Cross.Match v w R.l x x) :
    ∃ c : ℂ, T.proj.l (discrepancy δ F B x) * R.l - R.l * L.proj.l (discrepancy δ F B x) = c • R.l := by
  have hv := ht.self_of_nhds.2.2.2
  obtain ⟨f,hx,hf,h⟩ := Cross.exists_match hv hs.self_of_nhds.2.2.2 he hm
  have hf' : Tendsto f (𝓝 x) (𝓝 x) := by simpa only [hx] using hf.continuousAt.tendsto
  obtain ⟨p,hp,hn⟩ := equation hw he hf (ht.and ((hf'.eventually hs).and h))
  obtain ⟨d,hd,hu⟩ := Metric.mem_nhds_iff.mp
    (hf.eventually_analyticAt.and ((ht.and hF).and ((hf'.eventually (hs.and hF)).and h)))
  let U := Metric.ball x d
  have hU : U ∈ 𝓝 x := Metric.ball_mem_nhds x hd
  have ha : AnalyticOnNhd ℂ f U := fun _ hy => (hu hy).1
  have hh (y : ℂ) (hy : y ∈ U) : Sample δ F B y ∧ Sample δ F B (f y) :=
    ⟨(hu hy).2.1.2.2,(hu hy).2.2.1.2.2⟩
  have hstep (y : ℂ) (hy : y ∈ U) (N : Mat r) :
      FilteredLine.upper W.label (bridge F N y (f y)) ↔
        ∀ q, MapsTo N.mulVec (step W.label (W.H i (line P y)) q) (step W.label (W.H i (line P (f y))) q) := by
    rw [bridge_filtered _ (hh y hy).2.det]
    simp only [(hu hy).2.1.2.1.2.2,(hu hy).2.2.1.2.1.2.2]
  apply Cross.scalar_on_branch hv hD hE hf' hx he (h.and (ht.mono fun _ hg => hg.2.2.2.nonzero))
  filter_upwards [hU] with t ht'
  let D := discrepancy δ F B
  let M := deltaAction D (insert L T R.l) x (f x) - deltaAction D (insert L T R.l) t (f t)
  have hM (y : ℂ) (hy : y ∈ U) : Cross.Match v w (restrict L T M) y (f y) := by
    apply restricts (hu hy).2.1.1 (hu hy).2.2.1.1
    apply (hstep y hy M).mp _ 1
    intro j k hj
    apply comparison_agrees Metric.isOpen_ball (convex_ball _ _).isPreconnected (mem_of_mem_nhds hU) ht' ha hh hp hn
      (insert L T R.l) (rational L T R) _ y hy
    intro z hz
    obtain ⟨⟨h₁,_⟩,⟨h₂,_⟩,h₃⟩ := (hu hz).2
    apply (hstep z hz _).mpr _ j k hj
    exact (intertwines h₁ h₂ he h₃).maps_step (W.polarized _ _ h₁.2.1).basis (W.polarized _ _ h₂.2.1).basis
  have hk : ∀ᶠ y in 𝓝 x, rayMatch v (R.v * restrict L T M) y y := by
    filter_upwards [hU] with y hy
    exact ((hu hy).2.2.2.reverse (hu hy).2.1.1.2.2.2.nonzero).compose (hM y hy)
  obtain ⟨c,hc⟩ := scalar_of_ray hv.polarized hv.shape hv.analytic hv.nonzero hv.highest hv.moving hv.null hk
  refine ⟨c,?_⟩
  have hR := congrArg (fun X : Mat 3 => R.l * X) hc
  simpa only [←mul_assoc,R.lv,one_mul,mul_smul_comm,mul_one,M,restrict_sub,restrict_action,hx,D] using hR
end
end ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks
