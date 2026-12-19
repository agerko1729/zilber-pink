import ZilberPink.MarkingHomotopy
import ZilberPink.MotionHomeomorph

/-!
# Lifting a test disk to a labeling of the moving punctures
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

open Metric

variable {Y : Type*} [TopologicalSpace Y] {U : Set ℂ}

/-- The sheets of the covering locate distinct punctures.
Only a germ of the holomorphic coordinate is required at each point. -/
structure Punctures (U : Set ℂ) (Y : Type*) [TopologicalSpace Y] where
  proj : Y → U
  cover : IsCoveringMap proj
  site : Y → ℂ
  unique : ∀ i j, proj i = proj j → site i = site j → i = j
  branch : Y → ℂ → ℂ
  diff : ∀ i, DifferentiableAt ℂ (branch i) (proj i)
  germ : ∀ i, site =ᶠ[𝓝 i] fun j => branch i (proj j)

variable (D : Punctures U Y) {ι : Type*} (q : ι → Y)
    {T : ℂ → ℂ} (hm : MapsTo T (ball 0 1) U) (hd : DifferentiableOn ℂ T (ball 0 1))
    (hq : ∀ i, (D.proj (q i)).val = T 0) (hi : Injective q)

include hm hd hq hi in
theorem Punctures.lift_disk :
    ∃ f : ℂ → ι → ℂ, (∀ i, DifferentiableOn ℂ (fun t => f t i) (ball 0 1)) ∧
      (∀ t ∈ ball (0:ℂ) 1, Injective (f t)) ∧ (∀ i, f 0 i = D.site (q i)) ∧
      ∀ i, deriv (fun t => f t i) 0 = deriv (D.branch (q i)) (T 0) * deriv T 0 := by
  classical
  let B := ball (0:ℂ) 1
  have hb : (0:ℂ) ∈ B := mem_ball_self zero_lt_one
  letI : ContractibleSpace B := (convex_ball _ _).contractibleSpace ⟨0,hb⟩
  letI : LocPathConnectedSpace B := isOpen_ball.locPathConnectedSpace
  let G : C(B,U) := ⟨fun t => ⟨T t,hm t.2⟩,(continuousOn_iff_continuous_restrict.mp hd.continuousOn).subtype_mk _⟩
  have he (i : ι) := (D.cover.existsUnique_continuousMap_lifts G ⟨0,hb⟩ (q i) (Subtype.ext (hq i))).exists
  choose F h₀ hF using he
  let L := fun (i : ι) t => if h : t ∈ B then F i ⟨t,h⟩ else q i
  let f := fun t i => D.site (L i t)
  have hc (i : ι) : ContinuousOn (L i) B := by
    rw [continuousOn_iff_continuous_restrict,show B.restrict (L i) = F i from funext fun t => dif_pos t.2]
    exact (F i).continuous
  have hL (i : ι) (t) (ht : t ∈ B) : (D.proj (L i t)).val = T t := by
    rw [show L i t = _ from dif_pos ht]
    exact congrArg Subtype.val (congrFun (hF i) ⟨t,ht⟩)
  have hl (i : ι) : L i 0 = q i := (dif_pos hb).trans (h₀ i)
  have hdf (i : ι) (t) (ht : t ∈ B) :
      HasDerivAt (fun z => f z i) (deriv (D.branch (L i t)) (T t)*deriv T t) t := by
    have ht' := isOpen_ball.mem_nhds ht
    have hg := D.diff (L i t)
    rw [hL i t ht] at hg
    refine (hg.hasDerivAt.comp t (hd.differentiableAt ht').hasDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [((hc i).continuousAt ht').tendsto.eventually (D.germ (L i t)),ht'] with z hz ht
    exact hz.trans (congrArg _ (hL i z ht))
  refine ⟨f,fun i t ht => (hdf i t ht).differentiableAt.differentiableWithinAt,?_,
    fun i => congrArg _ (hl i),fun i => ?_⟩
  · intro t ht i j hij
    have hh := D.unique _ _ (Subtype.ext ((hL i t ht).trans (hL j t ht).symm)) hij
    change L i t = L j t at hh
    simp only [L,dif_pos (show t ∈ B from ht)] at hh
    have h := D.cover.eq_of_comp_eq (F i).continuous (F j).continuous
      ((hF i).trans (hF j).symm) ⟨t,ht⟩ hh
    exact hi ((h₀ i).symm.trans ((congrFun h ⟨0,hb⟩).trans (h₀ j)))
  simpa only [hl] using (hdf i 0 hb).deriv

end
end ZilberPink.Energy.Motion
