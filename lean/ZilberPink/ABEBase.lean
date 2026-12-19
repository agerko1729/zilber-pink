import ZilberPink.AAVBranch
import ZilberPink.ZLLands

/-!
# Transferring analytic equations on the projected base

One neighborhood of the limit works for an arbitrary family
of analytic equations, without bounds on the number of tests.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Precision Filter MvPolynomial
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {j : Fin n} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {Z : ℕ → Subvariety X} {x y : ℕ → X}

theorem BaseLocus.analytic_transfer (B : BaseLocus (M := M) I u j Z x) (h : M.BaseSamples I u g j Z x)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) (hM : M.StableOverAlgebraics)
    {b : Vec n} (hx : Tendsto (M.chart j ∘ x) (I : Filter ℕ) (𝓝 b))
    (hy : ∀ᶠ a in (I : Filter ℕ), M.rep (y a) j ≠ 0)
    (he : ∀ i, Negligible I u g (fun a => M.chart j (x a) i - M.chart j (y a) i))
    {U : Set (Vec n)} (hU : U ∈ 𝓝 b) :
    ∀ᶠ a in (I : Filter ℕ), ∀ f : Vec n → ℂ, AnalyticOnNhd ℂ f U →
      M.Near (x a) (fun z => z ∈ (B.Y a : Set X) → f (M.chart j z) = 0) →
      M.Near (y a) (fun z => z ∈ (B.Y a : Set X) → f (M.chart j z) = 0) := by
  let z := M.chart j ∘ x
  let w := M.chart j ∘ y
  have hm (i) := Sampling.moderate_of_limit hu (tendsto_pi_nhds.mp hx i)
  have ht := B.transfer h hu hM hm (h.mem.mono fun _ h => h.2) (fun _ => by simpa using negligible_zero I u g)
  let R := fun a => 32 * dist (w a) (z a)
  have hsmall : NegligibleNorm I u g (fun a => z a - w a) := (negligibleNorm_vec hu).mpr he
  have hR : NegligibleNorm I u g R :=
    NegligibleNorm.of_mul hu (ModerateNorm.of_tendsto hu (tendsto_const_nhds (x := (32 : ℝ)))) hsmall
      (.of_forall fun a => by simp [R,dist_eq_norm,norm_sub_rev])
  have hA := eventually_ball_of_negligible (x := z) (P := fun _ v => v ∈ U) hR (fun v hv =>
    (tendsto_of_negligible_coords hu hx ((negligibleNorm_vec hu).mp hv)).eventually hU)
  filter_upwards [h.mem,hy,B.component,B.N.system.zero,ht,hA,B.N.derivative_bound hu hm h.gap (y := w) he]
    with a hx hy hc hz ht hA hd f hf hnear
  obtain ⟨W,hW,h'⟩ := hnear.in_chart hx.2
  have ha : ∀ᶠ v in 𝓝 (z a), B.N.delta a v ∈ B.N.tangentSpace a → f v = 0 := by
    filter_upwards [ht,hW] with v ht hv hh
    obtain ⟨z,hz',hj,he⟩ := ht ((B.N.delta_iff hz v).mp hh)
    exact he ▸ h' z hj (he.symm ▸ hv) hz'
  have hb : ∀ᶠ v in 𝓝 (w a), B.N.delta a v ∈ B.N.tangentSpace a → f v = 0 :=
    Locus.near_analytic_fiber_zero (Locus.analytic_normalized _ _) hd _ (fun _ hv => hf _ (hA _ hv)) ha
  refine ⟨j,hy,_,hb,fun t hj hv hY => hv ((B.N.delta_iff hz _).mpr ?_)⟩
  exact (B.N.equations_iff a _).mp (hc.1 hY hj)

end ZilberPink.Coordinates.ProjectiveModel
