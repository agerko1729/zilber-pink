import ZilberPink.RiemannMomentCover
import ZilberPink.RiemannModelExistence

/-!
# A presentation of an arbitrary finite topological cover by polynomial moments
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Moments
open Coordinates
variable {n d m : ℕ}

variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P} [T2Space Ω] (S : Sheets π)

theorem presents_cover (F : S.CoordinatesOn n) (h : ∀ t, ∃ k, Injective (fun i => F.v (S.list t i) k)) :
    ∃ m, ∃ a : Base S.degree n m P, ∀ t, Presents a.val t.val (F.v ∘ S.list t) := by
  choose p hp using exists_moment S F.controlled
  obtain ⟨m,a,ha⟩ := encode p
  have he (t : punctured P) : Presents a t.val (F.v ∘ S.list t) := by
    refine ⟨h t,fun b w => ?_⟩
    rw [ha,← Polynomial.eval_map,hp,eval_table]
  exact ⟨m,⟨a,fun t ht => ⟨_,he ⟨t,ht⟩⟩⟩,he⟩

theorem homeomorph_of_presents (F : S.CoordinatesOn n) (a : Base S.degree n m P)
    (ha : ∀ t, Presents a.val t.val (F.v ∘ S.list t)) :
    ∃ e : Ω ≃ₜ (plane a).Total, ∀ x, (plane a).proj (e x) = π x := by
  have hv (x : Ω) : Satisfies a.val (π x).val (F.v x) := by
    obtain ⟨i,hi⟩ := S.list_surj (rfl : π x = π x)
    exact ((ha _).satisfies_iff _).mpr ⟨i,congrArg _ hi⟩
  let f := fun x => (⟨(π x,F.v x),hv x⟩ : (plane a).Total)
  have hi : Injective f := fun x y h => F.separates x y
    (congrArg (plane a).proj h) (congrArg (plane a).v h)
  have hs : Surjective f := by
    intro z
    obtain ⟨i,h⟩ := ((ha z.val.1).satisfies_iff _).mp z.property
    exact ⟨_,Subtype.ext (Prod.ext (S.list_proj _ i) h)⟩
  have hc : Continuous f :=
    (S.cover.continuous.prodMk (continuous_pi fun k => (F.controlled k).continuous)).subtype_mk _
  have hp : IsProperMap π := isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨S.cover.continuous,Characters.Equation.closed_constant_fibers S.cover.isLocalHomeomorph S.size,
      fun u => (S.size u).1.isCompact⟩
  have hk := isProperMap_of_comp_of_t2 hc (plane a).cont hp
  exact ⟨(Equiv.ofBijective f ⟨hi,hs⟩).toHomeomorphOfContinuousClosed hc hk.isClosedMap,fun _ => rfl⟩

theorem exists_presentation :
    ∃ (n m : ℕ) (a : Base S.degree n m P) (e : Ω ≃ₜ (plane a).Total), ∀ x, (plane a).proj (e x) = π x := by
  obtain ⟨n,F,h⟩ := S.exists_distinct_coordinates S.separators
  obtain ⟨m,a,ha⟩ := presents_cover S F h
  obtain ⟨e,he⟩ := homeomorph_of_presents S F a ha
  exact ⟨n,m,a,e,he⟩

end Moments

end
end ZilberPink.RiemannCover
