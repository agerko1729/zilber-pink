import ZilberPink.CharacterBranches
import ZilberPink.CharacterOverlap
import ZilberPink.CharacterCover

/-!
# A disk lifts to a common sheet before its punctures are labeled
-/

/-!
## The individual punctures form a covering of the parameter sheets
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Family
variable {B : Type*} [TopologicalSpace B] {q : ℕ} (D : Family B q)

def atSite (x : B) : Fin q ≃ ((D.X x).P : Set ℂ) :=
  (Equiv.ofInjective (D.sites x) (D.sites x).injective).trans (Equiv.setCongr (D.cover x))

def siteTr (x y : B) (hy : y ∈ (D.chart x).patch) :
    ((D.X x).P : Set ℂ) ≃ ((D.X y).P : Set ℂ) :=
  let g := ((D.chart x).e y hy).map
  g.toEquiv.subtypeEquiv (by
    intro z
    have he : g '' ((D.X x).P : Set ℂ) = ((D.X y).P : Set ℂ) := by
      rw [← D.cover,← range_comp,show g ∘ D.sites x = D.branch x y from funext ((D.chart x).values y hy),
        (D.chart x).cover y hy]
    rw [← he]
    exact (g.injective.mem_set_image).symm)

def siteSheets : Sheets B (fun x => ((D.X x).P : Set ℂ)) where
  patch x := (D.chart x).patch
  mem x := (D.chart x).mem
  opened x := (D.chart x).opened
  tr := D.siteTr
  self x a := by
    apply Subtype.ext
    change ((D.chart x).e x _).map a = a.val
    rw [(D.chart x).self]
    rfl
  agree x y hy := ((D.chart x).agree_sites (D.chart y) hy).mono
    fun _ hh h k a => Subtype.ext (hh h k a.property).symm

def siteLabel (x : B) (i : Fin q) : D.siteSheets.Total := ⟨x,D.atSite x i⟩

def site (v : D.siteSheets.Total) : ℂ := v.label.val

def siteIndex (v : D.siteSheets.Total) : Fin q := (D.atSite v.proj).symm v.label

theorem site_germ (v : D.siteSheets.Total) :
    D.site =ᶠ[𝓝 v] fun w => D.branch v.proj w.proj (D.siteIndex v) := by
  have hv : v ∈ D.siteSheets.band v.proj {v.label} :=
    ⟨_,((D.siteSheets.tr _ _ _).symm_apply_eq).mpr (D.siteSheets.self _ _).symm⟩
  filter_upwards [(D.siteSheets.open_band _ _).eventually_mem hv] with w hw
  obtain ⟨k,he⟩ := hw
  have hh := ((D.siteSheets.tr _ _ k).symm_apply_eq).mp he
  have hi : D.sites v.proj (D.siteIndex v) = v.label.val :=
    congrArg Subtype.val ((D.atSite _).apply_symm_apply _)
  exact (congrArg Subtype.val hh).trans
    ((congrArg ((D.chart v.proj).e w.proj k).map hi.symm).trans ((D.chart _).values w.proj k (D.siteIndex v)))

end Family

end
end ZilberPink.Energy.Characters

/-! ## Lifting the disk -/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Metric
namespace Family
variable {B : Type*} [TopologicalSpace B] {q : ℕ} (D : Family B q)
    {U : Set ℂ} {π : B → U}

theorem site_eq {u v : D.siteSheets.Total} (h : u.proj = v.proj) (h' : D.site u = D.site v) : u = v := by
  obtain ⟨x,a⟩ := u
  obtain ⟨y,b⟩ := v
  change x = y at h
  subst y
  exact congrArg (Sheets.Total.mk x) (Subtype.ext h')

variable {D} (H : D.Branches π)

theorem Branches.site_germ (v : D.siteSheets.Total) :
    D.site =ᶠ[𝓝 v] fun w => H.F v.proj (D.siteIndex v) (π w.proj) := by
  filter_upwards [D.site_germ v,(D.siteSheets.continuous_proj.tendsto v).eventually (H.germ _)] with w h h'
  exact h.trans (h' _)

theorem Branches.lift_disk (hc : IsCoveringMap π) (x : B)
    {T : ℂ → ℂ} (hm : MapsTo T (ball 0 1) U) (hd : DifferentiableOn ℂ T (ball 0 1))
    (ha : T 0 = (π x).val) :
    ∃ f : ℂ → Fin q → ℂ, (∀ i, DifferentiableOn ℂ (fun t => f t i) (ball 0 1)) ∧
      (∀ t ∈ ball (0:ℂ) 1, Injective (f t)) ∧ (∀ i, f 0 i = D.sites x i) ∧
      ∀ i, deriv (fun t => f t i) 0 = deriv (H.F x i) (T 0) * deriv T 0 := by
  classical
  let O := ball (0:ℂ) 1
  have hb : (0:ℂ) ∈ O := mem_ball_self zero_lt_one
  letI : ContractibleSpace O := (convex_ball _ _).contractibleSpace ⟨0,hb⟩
  letI : LocPathConnectedSpace O := isOpen_ball.locPathConnectedSpace
  let G : C(O,U) := ⟨fun t => ⟨T t,hm t.2⟩,(continuousOn_iff_continuous_restrict.mp hd.continuousOn).subtype_mk _⟩
  obtain ⟨M,hM₀,hM⟩ := (hc.existsUnique_continuousMap_lifts G ⟨0,hb⟩ x (Subtype.ext ha.symm)).exists
  have he (i : Fin q) := (D.siteSheets.covering.existsUnique_continuousMap_lifts M ⟨0,hb⟩ (D.siteLabel x i) hM₀.symm).exists
  choose F h₀ hF using he
  let L := fun (i : Fin q) t => if h : t ∈ O then F i ⟨t,h⟩ else D.siteLabel x i
  let f := fun t i => D.site (L i t)
  have hc (i : Fin q) : ContinuousOn (L i) O := by
    rw [continuousOn_iff_continuous_restrict,show O.restrict (L i) = F i from funext fun t => dif_pos t.2]
    exact (F i).continuous
  have hL (i : Fin q) (t) (ht : t ∈ O) : (π (L i t).proj).val = T t := by
    rw [show L i t = _ from dif_pos ht]
    exact congrArg Subtype.val ((congrArg π (congrFun (hF i) ⟨t,ht⟩)).trans (congrFun hM ⟨t,ht⟩))
  have hl (i : Fin q) : L i 0 = D.siteLabel x i := (dif_pos hb).trans (h₀ i)
  have hdf (i : Fin q) (t) (ht : t ∈ O) :
      HasDerivAt (fun z => f z i) (deriv (H.F (L i t).proj (D.siteIndex (L i t))) (T t)*deriv T t) t := by
    have ht' := isOpen_ball.mem_nhds ht
    have hg := (H.analytic (L i t).proj (D.siteIndex (L i t))).differentiableAt
    rw [hL i t ht] at hg
    refine (hg.hasDerivAt.comp t (hd.differentiableAt ht').hasDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [((hc i).continuousAt ht').tendsto.eventually (H.site_germ (L i t)),ht'] with z hz ht
    exact hz.trans (congrArg _ (hL i z ht))
  refine ⟨f,fun i t ht => (hdf i t ht).differentiableAt.differentiableWithinAt,?_,
    fun i => congrArg D.site (hl i),fun i => ?_⟩
  · intro t ht i j hij
    have h₁ (k : Fin q) : (L k t).proj = M ⟨t,ht⟩ := by
      rw [show L k t = _ from dif_pos ht]
      exact congrFun (hF k) ⟨t,ht⟩
    have hh := D.site_eq ((h₁ i).trans (h₁ j).symm) hij
    change L i t = L j t at hh
    simp only [L,dif_pos (show t ∈ O from ht)] at hh
    have h := D.siteSheets.covering.eq_of_comp_eq (F i).continuous (F j).continuous
      ((hF i).trans (hF j).symm) ⟨t,ht⟩ hh
    exact (D.sites x).injective (congrArg D.site ((h₀ i).symm.trans ((congrFun h ⟨0,hb⟩).trans (h₀ j))))
  have hu := (hdf i 0 hb).deriv
  rw [hl,show D.siteIndex (D.siteLabel x i) = i from (D.atSite x).symm_apply_apply i] at hu
  exact hu

end Family

end
end ZilberPink.Energy.Characters
