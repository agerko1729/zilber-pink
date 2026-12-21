import ZilberPink.BKUCrossArithmetic
import ZilberPink.PGAmbientGraph
import ZilberPink.PeriodRationalCofinite
import ZilberPink.AALCurveProjection

/-!
# An arithmetic correspondence through a diagonal point of a curve
-/

namespace ZilberPink.Coordinates.ReturnLocus

open Function Set Filter
open scoped Topology
noncomputable section

variable (B : ModelObj)

theorem component_through {x : B.X} {P : B.X → Prop} {S : Set B.X} (hS : IsClosed S)
    (h : ∃ᶠ t in 𝓝 (B.M.point x), B.M.value t ∈ S ∧ P (B.M.value t)) :
    ∃ Y : Subvariety B.X, (Y : Set B.X) ⊆ S ∧ x ∈ (Y : Set B.X) ∧ ∃ y ∈ (Y : Set B.X), P y := by
  letI := B.M.noetherian
  let F := {Y ∈ maximalMembers (inside S) | ∃ y ∈ (Y : Set B.X), P y}
  have hf : F.Finite := (finite_maximalMembers_inside hS).subset (fun _ hY => hY.1)
  have hc : IsClosed (⋃ Y ∈ F, (Y : Set B.X)) := hf.isClosed_biUnion fun Y _ => Y.isClosed
  have hh : ∃ᶠ t in 𝓝 (B.M.point x), B.M.value t ∈ ⋃ Y ∈ F, (Y : Set B.X) := by
    refine h.mono fun t ⟨ht,hp⟩ => ?_
    obtain ⟨Y,hy,he⟩ := exists_maximal_inside hS (Z:=point (B.M.value t)) (singleton_subset_iff.mpr ht)
    exact mem_iUnion₂.mpr ⟨Y,⟨hy,_,he rfl,hp⟩,he rfl⟩
  have hx := mem_closure_iff_frequently.mpr (show ∃ᶠ t in 𝓝 (B.M.point x),
    t ∈ B.M.value ⁻¹' (⋃ Y ∈ F, (Y : Set B.X)) from hh)
  rw [(hc.preimage B.M.continuous_value).closure_eq] at hx
  obtain ⟨Y,hy,hx⟩ := mem_iUnion₂.mp hx
  exact ⟨Y,hy.1.1,hx,hy.2⟩

variable {B} {x : B.X} {Y : Subvariety (B.product B).X} {u : (B.product B).X}

theorem dominant_on_curve (hd : sdim (whole B.X) ≤ 1) {f : (B.product B).X → B.X}
    (hf : (B.product B).M.RegularInCharts B.M f)
    (hx : (⟨x,x⟩ : (B.product B).X) ∈ (Y : Set (B.product B).X)) (hu : u ∈ (Y : Set (B.product B).X))
    (hne : f u ≠ f ⟨x,x⟩) : hf.imageClosure Y = whole B.X := by
  by_contra hn
  obtain ⟨z,hz⟩ := eq_point_of_lt_curve B.smooth.1 hd hn
  have h (t : (B.product B).X) (ht : t ∈ (Y : Set (B.product B).X)) : f t = z := by
    have he : f t ∈ (hf.imageClosure Y : Set B.X) := subset_closure ⟨t,ht,rfl⟩
    rw [hz] at he
    exact he
  exact hne ((h u hu).trans (h _ hx).symm)

theorem algebraic_diagonal_of_intersection (hb : B.M.StableOverAlgebraics)
    (hd : sdim Y ≤ 1) (hy : Chow.DefinedOverAlgebraics (B.product B).M.chow (Y : Set (B.product B).X))
    (hx : (⟨x,x⟩ : (B.product B).X) ∈ (Y : Set (B.product B).X))
    (hu : u ∈ (Y : Set (B.product B).X)) (hne : u.fst ≠ u.snd) : B.M.AlgebraicPoint x := by
  let D := {t : (B.product B).X | t.fst = t.snd}
  let S := (Y : Set (B.product B).X) ∩ D
  have hf : S.Finite := (B.product B).M.finite_proper_curve hd (Y.isClosed.inter B.M.isClosed_segre_diagonal)
    inter_subset_left (fun h => hne (h hu).2)
  let h := B.M.stableOverAlgebraics_segre B.M hb hb
  apply hb.algebraicPoint_of_finite_orbit x
  refine (hf.image (fun t => t.fst)).subset ?_
  rintro _ ⟨σ,rfl⟩
  have ht : h.act σ ⟨x,x⟩ ∈ (Y : Set (B.product B).X) := by
    rw [←h.image_eq_of_definedOverAlgebraics hy σ]
    exact mem_image_of_mem _ hx
  rw [B.M.act_segre B.M hb hb] at ht
  exact ⟨_,⟨ht,rfl⟩,rfl⟩

end
end ZilberPink.Coordinates.ReturnLocus
