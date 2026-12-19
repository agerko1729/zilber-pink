import ZilberPink.ScottMatrices
import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# A finite-dimensional family of functions is determined by finitely many evaluations
-/

namespace ZilberPink.Tannakian

open Set Function Module

variable {K X B E : Type} [Field K] [AddCommGroup E] [Module K E]

theorem finite_generators (v : B → E) (h : (Submodule.span K (range v)).FG) :
    ∃ S : Finset B, ∀ b, v b ∈ Submodule.span K (v '' (S : Set B)) := by
  classical
  obtain ⟨T,hT⟩ := h
  obtain ⟨U,hU,hu⟩ := Submodule.subset_span_finite_of_subset_span
    (show (T : Set E) ⊆ Submodule.span K (range v) by rw [← hT]; exact Submodule.subset_span)
  choose j hj using fun i : U => hU i.property
  refine ⟨Finset.univ.image j,fun b => ?_⟩
  have he : (U : Set E) ⊆ v '' (↑(Finset.univ.image j) : Set B) :=
    fun y hy => ⟨j ⟨y,hy⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),hj _⟩
  have hm := (Submodule.span_le.mpr hu).trans (Submodule.span_mono he)
  rw [hT] at hm
  exact hm (Submodule.subset_span (mem_range_self b))

theorem finite_evaluations (U : Submodule K (X → K)) (h : U.FG) :
    ∃ S : Finset X, ∀ f ∈ U, ∀ g ∈ U, (∀ x ∈ S, f x = g x) → f = g := by
  haveI : FiniteDimensional K U := Module.Finite.of_fg h
  let v := fun x : X => (LinearMap.proj x).comp U.subtype
  obtain ⟨S,hS⟩ := finite_generators (K := K) v (Module.Finite.iff_fg.mp inferInstance)
  refine ⟨S,fun f hf g hg he => funext fun x => ?_⟩
  let w : U := ⟨f-g,U.sub_mem hf hg⟩
  let L : (U →ₗ[K] K) →ₗ[K] K := (Module.Dual.eval K U) w
  have hm : Submodule.span K (v '' (S : Set X)) ≤ L.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y,hy,rfl⟩
    exact sub_eq_zero.mpr (he y hy)
  exact sub_eq_zero.mp (hm (hS x))

theorem finite_family (f : B → X → K) (h : (Submodule.span K (range f)).FG)
    (hf : ∀ x, (range fun b => f b x).Finite) : (range f).Finite := by
  obtain ⟨S,hS⟩ := finite_evaluations _ h
  let p := fun (g : X → K) (x : S) => g x
  have hi : InjOn p (range f) := by
    intro g hg u hu he
    exact hS _ (Submodule.subset_span hg) _ (Submodule.subset_span hu) (fun x hx => congrFun he ⟨x,hx⟩)
  apply Set.Finite.of_finite_image _ hi
  refine (Set.Finite.pi fun x : S => hf x).subset ?_
  rintro _ ⟨_,⟨b,rfl⟩,rfl⟩ x _
  exact mem_range_self b

end ZilberPink.Tannakian
