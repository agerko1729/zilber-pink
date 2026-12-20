import ZilberPink.LowFamilyMeagre
import ZilberPink.AnalyticCritical

/-!
# Lower-dimensional holomorphic parametrizations of critical values
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Metric Module
namespace LowerDimension
variable {k n d : ℕ} {A : Set (Vec k)} {U : Set (Vec n)} {F : Vec n → Vec k}

theorem Small.biUnion {I : Type} {C : Set I} {T : I → Set (Vec n)} (hc : C.Countable)
    (h : ∀ c ∈ C, Small k (T c)) : Small k (⋃ c ∈ C, T c) := by
  letI := hc.to_subtype
  apply (Small.union (fun c : C => h c c.property)).subset
  intro x hx
  obtain ⟨c,hc,hx⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion_of_mem (⟨c,hc⟩ : C) hx

private theorem small_fixed {f : Vec k → Vec k} (ha : AnalyticOnNhd ℂ f A)
    (he : ∀ x ∈ A, f x = x) (hn : ∀ x ∈ A, ¬ f =ᶠ[𝓝 x] id) : Small k A := by
  rw [← image_id A]
  apply Small.of_near
  intro x hx
  obtain ⟨r,hr,hf⟩ := Metric.mem_nhds_iff.mp (ha x hx).eventually_analyticAt
  obtain ⟨u,hu,hu'⟩ : ∃ u ∈ ball x r, f u ≠ u := by
    by_contra! h
    exact hn x hx (mem_of_superset (ball_mem_nhds _ hr) h)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu'
  let g := fun y : Vec k => f y i - y i
  have hg : AnalyticOnNhd ℂ g (ball x r) := fun y hy =>
    (analyticAt_pi_iff.mp (hf hy) i).sub ((ContinuousLinearMap.proj (R:=ℂ) i).analyticAt y)
  obtain ⟨C,hC,ht,hs⟩ := exists_zero_charts isOpen_ball (isConnected_ball hr).isPreconnected hg
    ⟨u,hu,sub_ne_zero.mpr hi⟩
  have hk : k-1 < k := by have := i.isLt; omega
  refine ⟨_,Small.biUnion hC (fun c hc => Small.image hk (ht c hc).2.1),?_⟩
  filter_upwards [ball_mem_nhds x hr] with y hy hy'
  exact hs ⟨hy,by simp only [g,id_eq,he y hy',sub_self]⟩

theorem small_critical (ho : IsOpen U) (ha : AnalyticOnNhd ℂ F U) :
    Small k (F '' {x ∈ U | ¬ Surjective (fderiv ℂ F x)}) := by
  let X := {x ∈ U | ¬ Surjective (fderiv ℂ F x)}
  have h : AnalyticOnNhd ℂ F X := fun x hx => ha x hx.1
  obtain ⟨C,hc,hs,he⟩ := (analyticParametrizations_critical ho ha).sectionCover h
  refine (Small.biUnion hc ?_).subset he
  intro c hh
  obtain ⟨_,hg,hu,hf⟩ := hs c hh
  apply small_fixed (f := F ∘ c.1) (fun x hx => (h _ (hu hx)).comp (hg _ hx)) hf
  intro x hx hi
  have hd := hi.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_id,fderiv_comp x (h _ (hu hx)).differentiableAt (hg _ hx).differentiableAt] at hd
  exact (hu hx).2 fun v => ⟨fderiv ℂ c.1 x v,congrArg (fun T : Vec k →L[ℂ] Vec k => T v) hd⟩

end LowerDimension
end
end ZilberPink.Coordinates
