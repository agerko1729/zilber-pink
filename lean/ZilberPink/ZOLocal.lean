import ZilberPink.ZLComponent
import ZilberPink.PrimeChartPlot

/-!
# A two-sided immersed plot of the low component

At the base sample the selected equations parametrize the entire
component germ. Their implicit inverse recovers all nearby points.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter MvPolynomial Precision
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {j : Fin n} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {Z : ℕ → Subvariety X} {x : ℕ → X} (B : BaseLocus (M := M) L u j Z x)

theorem BaseLocus.immersedPlot (h : M.BaseSamples L u g j Z x)
    (hu : Tendsto u (L : Filter ℕ) atTop) (hM : M.StableOverAlgebraics) :
    ∀ᶠ a in (L : Filter ℕ), Nonempty (M.ImmersedPlot (B.Y a) (x a) (Locus.dimension B.N.s)) := by
  classical
  filter_upwards [h.mem,B.contains,B.component,B.component_germ h hu hM,B.N.lands,B.N.system.zero]
    with a hx hle hcomp hc hl hz
  let C := B.N.chart a
  let I := M.chartIdeal j (B.Y a : Set X)
  obtain ⟨E,hE⟩ := IsNoetherian.noetherian I
  have hp (p) (hp : p ∈ E) : ∀ᶠ w in 𝓝 (M.chart j (x a)),
      (∀ i ∈ B.N.s, eval w (B.N.p a i) = 0) → eval w p = 0 :=
    hc p (show p ∈ I from hE ▸ Submodule.subset_span hp)
  have ht : Tendsto C.c (𝓝 0) (𝓝 (M.chart j (x a))) := by
    have he := C.analytic.continuousAt.tendsto
    rw [C.center] at he
    exact he
  have hv := M.eventually_affinePiece j (B.Y a) ⟨x a,hle hx.1,hx.2⟩ hx.2
  let P := fun t y => y ∈ (B.Y a : Set X) ∧ M.rep y j ≠ 0 ∧ M.chart j y = C.c t
  let f := fun t => if hm : ∃ y, P t y then hm.choose else x a
  have hf (t) (hm : ∃ y, P t y) : P t (f t) := by simpa only [f,dif_pos hm] using hm.choose_spec
  have ha : ∀ᶠ t in 𝓝 0, P t (f t) := by
    filter_upwards [ht.eventually hv,ht.eventually ((eventually_all_finset E).mpr hp),hl] with t hv hp he
    apply hf
    apply hv
    have hm : I ≤ RingHom.ker (eval (C.c t)) := by
      rw [← hE,Submodule.span_le]
      exact fun p hq => hp p hq ((B.N.equations_iff a _).mp he)
    exact hm
  have hj := ha.mono fun _ h => h.2.1
  have he : M.chart j ∘ f =ᶠ[𝓝 0] C.c := ha.mono fun _ h => h.2.2
  have h₀ : f 0 = x a := eq_of_chart_eq hj.self_of_nhds hx.2 (he.eq_of_nhds.trans C.center)
  have hr : M.Near (x a) (fun y => y ∈ (B.Y a : Set X) → M.rep y j ≠ 0 ∧ f (C.q (M.chart j y)) = y) := by
    refine ⟨j,hx.2,_,C.recovers,fun y hy hm hY => ?_⟩
    have hval := (B.N.equations_iff a _).mp (hcomp.1 hY hy)
    have hey := hm (fun i hi => sub_eq_zero.mpr ((hval i hi).trans (hz i hi).symm))
    have hfy := hf (C.q (M.chart j y)) ⟨y,hY,hy,hey.symm⟩
    exact ⟨hy,eq_of_chart_eq hfy.2.1 hy (hfy.2.2.trans hey)⟩
  refine ⟨⟨⟨j,f,C.q,⟨j,hj,C.analytic.congr he.symm⟩,h₀,ha.mono (fun _ h => h.1),
    C.back,C.zero,hr⟩,hj,?_⟩⟩
  change Function.Injective (fderiv ℂ (M.chart j ∘ f) 0)
  rw [he.fderiv_eq]
  exact C.immersed

end ZilberPink.Coordinates.ProjectiveModel
