import ZilberPink.YGAtlas
import ZilberPink.YDLocalTest

/-!
# Local regularity in the common coordinate
-/

namespace ZilberPink.Energy.PlaneAtlas

open Set Filter Function
open scoped Topology ContDiff

variable {Ω : Type*} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {f g : Ω → ℝ}

theorem Regular.continuous (hf : A.Regular f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let T := A.chart x
  have h : ContinuousAt (f ∘ T.lift) (A.proj x) :=
    (hf x).continuousOn.continuousAt (T.open_domain.mem_nhds (T.project (A.mem x)))
  refine (h.comp A.cont.continuousAt).congr_of_eventuallyEq ?_
  filter_upwards [T.open_image.mem_nhds (A.mem x)] with y hy
  exact (congrArg f (T.recover hy)).symm

theorem Regular.mul (hf : A.Regular f) (hg : A.Regular g) : A.Regular (fun x => f x * g x) :=
  fun i => Weak.local_mul (hf i) (hg i)

theorem Regular.comp (hf : A.Regular f) {q : ℝ → ℝ} (hq : ∀ x, ContDiffAt ℝ 1 q (f x)) :
    A.Regular (q ∘ f) :=
  fun i => Weak.local_comp (hf i) fun _ _ => hq _

theorem regular_proj {q : ℂ → ℝ} {U : Set ℂ} (hp : ∀ x, A.proj x ∈ U) (hq : LocallyLipschitzOn U q) :
    A.Regular (q ∘ A.proj) := by
  intro i z hz
  let T := A.chart i
  have hs : T.domain ⊆ U := fun y hy => T.proj y hy ▸ hp (T.lift y)
  obtain ⟨L,V,hV,hL⟩ := hq.mono hs hz
  refine ⟨L,V ∩ T.domain,inter_mem hV self_mem_nhdsWithin,fun x hx y hy => ?_⟩
  change edist (q (A.proj (T.lift x))) (q (A.proj (T.lift y))) ≤ _
  rw [T.proj x hx.2,T.proj y hy.2]
  exact hL hx.1 hy.1

theorem diff_proj (q : ℂ → ℝ) (x : Ω) : A.diff (q ∘ A.proj) x = fderiv ℝ q (A.proj x) := by
  let T := A.chart x
  have he : (q ∘ A.proj) ∘ T.lift =ᶠ[𝓝 (A.proj x)] q := by
    filter_upwards [T.open_domain.mem_nhds (T.project (A.mem x))] with z hz
    exact congrArg q (T.proj z hz)
  exact he.fderiv_eq

def Smooth (A : PlaneAtlas Ω) (f : Ω → ℝ) : Prop :=
  ∀ x, ContDiffAt ℝ ∞ (f ∘ (A.chart x).lift) (A.proj x)

theorem Smooth.regular (hf : A.Smooth f) : A.Regular f := by
  intro i z hz
  let T := A.chart i
  let x := T.lift z
  have h : ContDiffAt ℝ ∞ (f ∘ T.lift) (A.proj x) := (hf x).congr_of_eventuallyEq
    ((T.agree (A.chart x) (T.mem hz) (A.mem x)).fun_comp f)
  rw [show A.proj x = z from T.proj z hz] at h
  obtain ⟨K,V,hV,hK⟩ := (h.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
  exact ⟨K,V,nhdsWithin_le_nhds hV,hK⟩

theorem Smooth.one_sub (hf : A.Smooth f) : A.Smooth (fun x => 1 - f x) :=
  fun x => contDiffAt_const.sub (hf x)

end ZilberPink.Energy.PlaneAtlas
