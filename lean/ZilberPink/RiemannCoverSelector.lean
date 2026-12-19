import ZilberPink.RiemannCoverDivide

namespace ZilberPink.RiemannCover

open Function Set Filter MeasureTheory Energy
open scoped Topology ContDiff
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {f g : Ω → ℂ}

structure Selector (A : PlaneAtlas Ω) (f : Ω → ℂ) (x : Ω) : Prop where
  test : f ∈ tests A
  one : f =ᶠ[𝓝 x] fun _ => 1
  other : ∀ y, A.proj y = A.proj x → y ≠ x → f =ᶠ[𝓝 y] fun _ => 0

variable {x : Ω}

theorem selector_of_region (T : PlaneChart A.proj) (hx : x ∈ T.region)
    (hf : f ∈ tests A) (ht : tsupport f ⊆ T.region) (he : f =ᶠ[𝓝 x] fun _ => 1) : Selector A f x :=
  ⟨hf,he,fun _ hy hn => notMem_tsupport_iff_eventuallyEq.mp (fun hm => hn (T.injective (ht hm) hx hy))⟩

theorem exists_selector [T2Space Ω] (A : PlaneAtlas Ω) (x : Ω) :
    ∃ f, ∀ᶠ y in 𝓝 x, Selector A f y := by
  obtain ⟨b,hb,hc,ht,ho⟩ := A.exists_bump x
  let f : Ω → ℂ := fun y => b y
  have hk : tsupport f ⊆ tsupport b := closure_mono fun _ hh he => hh (by simp [f,he])
  have hf : f ∈ tests A := ⟨fun y => Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hb y),
    hc.of_isClosed_subset (isClosed_tsupport _) hk⟩
  have he : f =ᶠ[𝓝 x] fun _ => 1 := ho.mono fun _ hh => by simp [f,hh]
  refine ⟨f,?_⟩
  filter_upwards [(A.chart x).open_image.mem_nhds (A.mem x),eventually_eventually_nhds.mpr he] with y hy he'
  exact selector_of_region _ hy hf (hk.trans ht) he'

theorem Selector.away (h : Selector A f x) : Away A (W A plus f) (A.proj x) := by
  rintro ⟨y,hy,he⟩
  have hc : ∃ c, f =ᶠ[𝓝 y] fun _ => c := by
    by_cases hn : y = x
    · subst y; exact ⟨1,h.one⟩
    exact ⟨0,h.other y he hn⟩
  obtain ⟨c,hc⟩ := hc
  apply notMem_tsupport_iff_eventuallyEq.mpr _ hy
  filter_upwards [eventually_eventually_nhds.mpr hc] with z hz
  exact W_local plus hz

def kernel (A : PlaneAtlas Ω) (f : Ω → ℂ) (x : Ω) := divide A (W A plus f) (A.proj x)

theorem Selector.kernel (h : Selector A f x) : kernel A f x ∈ tests A :=
  h.away.test (test_W plus h.test)

theorem support_kernel : tsupport (kernel A f x) ⊆ tsupport f :=
  (support_divide _ _ _).trans (support_W plus)

theorem Selector.kernel_sub (hf : Selector A f x) (hg : Selector A g x) :
    ∃ h ∈ tests A, RiemannCover.kernel A f x - RiemannCover.kernel A g x = W A plus h := by
  have ha : Away A (f-g) (A.proj x) := by
    rintro ⟨y,hy,he⟩
    have hh : f =ᶠ[𝓝 y] g := by
      by_cases hn : y = x
      · subst y; exact hf.one.trans hg.one.symm
      exact (hf.other y he hn).trans (hg.other y he hn).symm
    exact notMem_tsupport_iff_eventuallyEq.mpr (hh.mono fun _ hz => sub_eq_zero.mpr hz) hy
  have ht := (tests A).sub_mem hf.test hg.test
  refine ⟨_,ha.test ht,?_⟩
  rw [ha.W_divide ht,W_sub plus hf.test.1 hg.test.1]
  funext z
  exact (sub_div _ _ _).symm

end
end ZilberPink.RiemannCover
