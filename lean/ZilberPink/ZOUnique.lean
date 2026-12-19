import ZilberPink.ZLLands

/-!
# Independence of the base component and the low tangent space

Moderate base samples with the same residue yield the same
arithmetic component almost everywhere, even when sampled on
different subvarieties. At a fixed tuple the low tangent
space is independent of the choice of maximal system.
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates MvPolynomial
open scoped Topology

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n}
    (N G : MaximalSystem L u x) (hu : Tendsto u (L : Filter ℕ) atTop)

include hu in
private theorem tangent_le :
    ∀ᶠ a in (L : Filter ℕ), ∀ v, (atPoint (N.p a) (x a)).mulVec v ∈ free N.s →
      (atPoint (G.p a) (x a)).mulVec v ∈ free G.s := by
  have he (i) (hi : i ∈ G.s) := N.exactLocus hu _ (G.system.low i) (G.system.zero.mono fun _ h => h i hi)
  filter_upwards [(eventually_all_finset G.s).mpr he] with a ha v hv i hi
  let C := N.chart a
  obtain ⟨w,hw⟩ := (C.tangent v).mpr hv
  let f := fun z : Vec n => eval z (G.p a i)
  have hf : AnalyticAt ℂ f (C.c 0) := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _
  have he : f ∘ C.c =ᶠ[𝓝 0] fun _ => 0 := ha i hi
  have ht := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hf.differentiableAt C.analytic.differentiableAt,C.center,fderiv_const_apply] at ht
  rw [← hw]
  exact (differential _ _ _).symm.trans (DFunLike.congr_fun ht w)

include hu in
theorem MaximalSystem.same_tangent :
    ∀ᶠ a in (L : Filter ℕ), ∀ v, (atPoint (N.p a) (x a)).mulVec v ∈ free N.s ↔
      (atPoint (G.p a) (x a)).mulVec v ∈ free G.s := by
  filter_upwards [tangent_le N G hu,tangent_le G N hu] with a h h' v
  exact ⟨h v,h' v⟩

end ZilberPink.Precision.Locus

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Precision
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {j : Fin n} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {Z W : ℕ → Subvariety X} {x y : ℕ → X} (B : BaseLocus (M := M) L u j Z x)
    (C : BaseLocus (M := M) L u j W y) (h : M.BaseSamples L u g j Z x) (h' : M.BaseSamples L u g j W y)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hM : M.StableOverAlgebraics)
    (hm : ∀ i, Moderate L u g (fun a => M.chart j (x a) i))
    (he : ∀ i, Negligible L u g (fun a => M.chart j (x a) i - M.chart j (y a) i))

include h h' hu hM hm he in
private theorem residue_le : ∀ᶠ a in (L : Filter ℕ), C.Y a ≤ B.Y a := by
  have hp := B.N.project C.N (Function.Embedding.refl _) hu hm h'.gap he
  have ht := B.transfer h hu hM hm (h'.mem.mono fun _ hh => hh.2) he
  filter_upwards [hp,ht,h'.mem,C.contains,C.component,C.N.system.zero] with a hp ht hy hc hl hz
  refine M.subset_closed_of_near (B.Y a).isClosed (hc hy.1) ⟨j,hy.2,_,hp.and ht,?_⟩
  intro w hw hh hY
  have hw' := (C.N.equations_iff a _).mp (hl.1 hY hw)
  have hm := hh.1 (fun i hi => sub_eq_zero.mpr ((hw' i hi).trans (hz i hi).symm))
  obtain ⟨v,hv,hj,heq⟩ := hh.2 hm
  exact eq_of_chart_eq hj hw heq ▸ hv

include h h' hu hM hm he in
theorem BaseLocus.eq_of_residue : B.Y =ᶠ[(L : Filter ℕ)] C.Y := by
  have hm' (i) : Moderate L u g (fun a => M.chart j (y a) i) := by
    simpa only [sub_sub_cancel] using (hm i).sub hu (he i).moderate
  have he' (i) : Negligible L u g (fun a => M.chart j (y a) i - M.chart j (x a) i) := by
    simpa only [neg_sub] using (he i).neg
  filter_upwards [residue_le B C h h' hu hM hm he,residue_le C B h' h hu hM hm' he'] with a h h'
  exact le_antisymm h' h

end ZilberPink.Coordinates.ProjectiveModel
