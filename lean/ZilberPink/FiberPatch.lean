import ZilberPink.VerticalPolynomial
import ZilberPink.AnalyticTests

/-!
# Polynomial descriptions of local fibers

Shrink the vertical neighborhood inside any prescribed one.
All roots of the prepared polynomial stay in the new neighborhood
and satisfy all the original tests exactly when they satisfy the
corresponding polynomial tests.
-/

namespace ZilberPink.Coordinates.Weierstrass

open ComplexGerms Filter Set
open scoped Topology

variable {d : ℕ} {x : Vec d} {w : ℂ} {S : Set (Vec d × ℂ)}

/-- The germ is contained in one analytic zero locus with
a nontrivial equation in the vertical variable. -/
def Vertical (S : Set (Vec d × ℂ)) (x : Vec d) (w : ℂ) : Prop :=
  ∃ f : Vec d × ℂ → ℂ, AnalyticAt ℂ f (x, w) ∧
    analyticOrderAt (fun z : ℂ => f (x, w + z)) 0 ≠ ⊤ ∧
    ∀ᶠ u in 𝓝 (x, w), u ∈ S → f u = 0

theorem Vertical.mono {T : Set (Vec d × ℂ)} (h : Vertical S x w) (ht : T ⊆ S) :
    Vertical T x w := by
  obtain ⟨f, ha, hn, hh⟩ := h
  exact ⟨f, ha, hn, hh.mono fun _ hy h => hy (ht h)⟩

theorem vertical_of_equations (he : ZerosAt S (x, w))
    (hn : ∃ᶠ z in 𝓝 (0 : ℂ), (x, w + z) ∉ S) : Vertical S x w := by
  classical
  obtain ⟨F, ha, he⟩ := he
  have ht : Tendsto (fun z : ℂ => (x, w + z)) (𝓝 0) (𝓝 (x, w)) := by
    have h : Continuous (fun z : ℂ => (x, w + z)) := by fun_prop
    simpa only [add_zero] using h.tendsto 0
  by_contra h
  have hz : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ f ∈ F, f (x, w + z) = 0 := by
    apply (eventually_all_finset F).mpr
    intro f hf
    apply analyticOrderAt_eq_top.mp
    exact not_ne_iff.mp (fun ho => h ⟨f, ha f hf, ho, he.mono fun _ hy hu => hy.mp hu f hf⟩)
  exact hn ((hz.and (ht.eventually he)).mono fun _ h hn => hn (h.2.mpr h.1))

/-- Near the central parameter, this describes the whole fiber
inside U, including the case when there are no solutions. -/
structure FiberPatch (S : Set (Vec d × ℂ)) (x : Vec d) (w : ℂ) (I : Type)
    (Q : Set I → Prop) where
  U : Set ℂ
  near : U ∈ 𝓝 w
  m : ℕ
  c : Vec d → Vec m
  r : I → Vec d → Vec m
  analytic : AnalyticAt ℂ c x
  center : c x = 0
  tests : ∀ i, AnalyticAt ℂ (r i) x
  eq : ∀ᶠ y in 𝓝 x, ∀ z, ((y, w + z) ∈ S ∧ w + z ∈ U ↔
    monic (c y) z = 0 ∧ Q {i | lower (r i y) z = 0})

theorem Vertical.exists_patch {I : Type} [Finite I] {Q : Set I → Prop}
    (h : Vertical S x w) (g : I → Vec d × ℂ → ℂ) (hg : ∀ i, AnalyticAt ℂ (g i) (x, w))
    (he : ∀ᶠ u in 𝓝 (x, w), u ∈ S ↔ Q {i | g i u = 0})
    {U : Set ℂ} (hu : U ∈ 𝓝 w) :
    ∃ a : FiberPatch S x w I Q, a.U ⊆ U := by
  obtain ⟨f, ha, hn, hh⟩ := h
  obtain ⟨m, c, hc, hc₀, hp⟩ := prepare_at ha hn
  choose r hr he' using fun i => remainder_at hc hc₀ (hg i)
  have ht : ∀ᶠ u in 𝓝 (x, w), u ∈ S ↔
      monic (c u.1) (u.2 - w) = 0 ∧ Q {i | g i u = 0} := by
    filter_upwards [hh, he, hp] with u hh he hp
    exact ⟨fun h => ⟨hp.mp (hh h), he.mp h⟩, fun h => he.mpr h.2⟩
  obtain ⟨T, hT, V, hV, hTV⟩ := mem_nhds_prod_iff.mp ht
  have hv : ∀ᶠ t in 𝓝 ((x, 0) : Vec d × ℂ), w + t.2 ∈ V ∩ U := by
    have h' : Continuous (fun t : Vec d × ℂ => w + t.2) := by fun_prop
    have h'' : Tendsto (fun t : Vec d × ℂ => w + t.2) (𝓝 (x, 0)) (𝓝 w) := by
      simpa using h'.tendsto (x, 0)
    exact h''.eventually (inter_mem hV hu)
  refine ⟨⟨V ∩ U, inter_mem hV hu, m, c, r, hc, hc₀, hr, ?_⟩, inter_subset_right⟩
  filter_upwards [hT, eventually_all.mpr he', eventually_all_roots hc hc₀ hv] with y hy hq hroot z
  have hyz (hz : w + z ∈ V ∩ U) :
      (y, w + z) ∈ S ↔ monic (c y) z = 0 ∧ Q {i | g i (y, w + z) = 0} := by
    have h := hTV (show (y, w + z) ∈ T ×ˢ V from ⟨hy, hz.1⟩)
    simpa only [mem_setOf_eq, add_sub_cancel_left] using h
  have hset (hz : monic (c y) z = 0) : {i | g i (y, w + z) = 0} = {i | lower (r i y) z = 0} :=
    Set.ext fun i => by simp only [mem_setOf_eq, hq i z hz]
  constructor
  · rintro ⟨h, hz⟩
    obtain ⟨hm, hg⟩ := (hyz hz).mp h
    exact ⟨hm, hset hm ▸ hg⟩
  · rintro ⟨hm, hg⟩
    have hz := hroot z hm
    exact ⟨(hyz hz).mpr ⟨hm, (hset hm).symm ▸ hg⟩, hz⟩

end ZilberPink.Coordinates.Weierstrass
