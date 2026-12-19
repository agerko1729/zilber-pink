import ZilberPink.ACPLocus
import ZilberPink.AAISheets
import ZilberPink.AABGeneric

/-!
# One equation for a finite projection

At any point in the good open, multiply the local
equations on the individual holomorphic sheets.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {S : Set X}

namespace CoverProjection

variable (F : M.CoverProjection d)

private theorem sheet_equation (h : M.PlotPrincipal S) {s : Vec d → F.region} {x : Vec d}
    (hs : ContinuousAt s x) (he : ∀ᶠ y in 𝓝 x, (F.proj (s y)).val = y) :
    ∃ f : Vec d → ℂ, AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x, M.value (s y).val ∈ S ↔ f y = 0 := by
  obtain ⟨b,hb,hl⟩ := F.local_form (s x)
  rw [he.self_of_nhds] at hb
  let g := fun y => M.value (s y).val
  have ha : AnalyticAt ℂ (M.chart F.j ∘ g) x := by
    apply hb.congr
    filter_upwards [hs.eventually hl,he] with y hy hy'
    rw [hy'] at hy
    exact hy.symm
  have hp : M.Plot (fun t => g (x + t)) :=
    ⟨F.j,.of_forall fun _ => F.coord_ne _ (s _).property,
      ha.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero x)⟩
  obtain ⟨f,hf,he⟩ := h hp
  have ht : AnalyticAt ℂ (fun y : Vec d => y - x) x := analyticAt_id.sub analyticAt_const
  refine ⟨fun y => f (y-x),hf.comp_of_eq ht (sub_self _),?_⟩
  have hu : Tendsto (fun y : Vec d => y-x) (𝓝 x) (𝓝 0) := by simpa using ht.continuousAt.tendsto
  simpa using hu.eventually he

theorem projection_equation (h : M.PlotPrincipal S) (x : Vec d) (hx : MvPolynomial.eval x F.p ≠ 0) :
    ∃ f : Vec d → ℂ, AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x, y ∈ F.projection S ↔ f y = 0 := by
  classical
  let W := {v : Vec d | MvPolynomial.eval v F.p ≠ 0}
  letI : PathConnectedSpace {t : Vec d // MvPolynomial.eval t F.p ≠ 0} :=
     isPathConnected_iff_pathConnectedSpace.mp (PathCover.pathConnected_polynomial hx)
  let r : Vec d → W := fun y => if ht : y ∈ W then ⟨y,ht⟩ else ⟨x,hx⟩
  have he : ∀ᶠ y in 𝓝 x, (r y).val = y := by
    have ha : AnalyticAt ℂ (fun y => MvPolynomial.eval y F.p) x :=
      AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) F.p
    filter_upwards [ha.continuousAt.eventually_ne hx] with y hy
    simp [r,show y ∈ W from hy]
  have hr : ContinuousAt r x := by
    apply tendsto_subtype_rng.mpr
    rw [he.self_of_nhds]
    exact tendsto_id.congr' (he.mono fun _ h => h.symm)
  obtain ⟨q,⟨B⟩⟩ := DirectImage.exists_sheets F.cover (r x) (F.finite (r x))
  let T := B (r x)
  let s := fun i z => (T.order (r z) i).val
  have hs (i : Fin q) : ContinuousAt (s i) x :=
    ((T.cont i).continuousAt (T.isOpen.mem_nhds T.mem)).comp hr
  have hu i z : F.proj (s i z) = r z := (T.order (r z) i).property
  choose f ha hh using fun i => F.sheet_equation h (hs i) (he.mono fun z hz => by rw [hu,hz])
  refine ⟨fun z => ∏ i, f i z,Finset.analyticAt_fun_prod _ fun i _ => ha i,?_⟩
  filter_upwards [he,eventually_all.mpr hh] with z hz ht
  constructor
  · rintro ⟨y,hy,hp⟩
    obtain ⟨i,hi⟩ := (T.order (r z)).surjective ⟨y,Subtype.ext (hp.trans hz.symm)⟩
    have hi' : s i z = y := congrArg Subtype.val hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((ht i).mp (hi'.symm ▸ hy))
  intro h
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp h
  exact ⟨s i z,(ht i).mpr hi,(congrArg Subtype.val (hu i z)).trans hz⟩

end CoverProjection

end ZilberPink.Coordinates.ProjectiveModel
