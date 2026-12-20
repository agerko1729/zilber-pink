import ZilberPink.ModularValuationExamples
import ZilberPink.AALCurveProjection
import ZilberPink.PeriodRationalCofinite

/-! An invariant in a single slot determines finitely many points over the algebraic numbers. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Set Function Filter
open scoped Topology
noncomputable section

open Coordinates Factors DisjointCusp TriangleCusp ModelObj
variable {k : ℕ} {a c : Vec k}

theorem finite_j_fiber (i : Fin k) (t : ℂ) :
    {x ∈ graph a c | js (origin.slot line k) x i = t}.Finite := by
  rcases {x ∈ graph a c | js (origin.slot line k) x i = t}.eq_empty_or_nonempty with he | ⟨x,hx,hh⟩
  · rw [he];exact finite_empty
  apply (finite_invariants k (invariants k x)).subset
  rintro y ⟨hy,h⟩
  exact congrArg into (RelatedValues.ext_slot hy hx (h.trans hh.symm))

theorem ArrayData.algebraic_of_j (E : ArrayData (Fin k)) {x : (power k).X} (hx : x ∈ graph E.pole E.shift)
    {i : Fin k} (ht : IsAlgebraic ℚ (js (origin.slot line k) x i)) : (power k).M.AlgebraicPoint x := by
  apply (stable k).algebraicPoint_of_finite_orbit
  apply (finite_j_fiber (a:=E.pole) (c:=E.shift) i (js (origin.slot line k) x i)).subset
  rintro _ ⟨σ,rfl⟩
  constructor
  · rw [← (stable k).image_eq_of_definedOverAlgebraics E.graph_defined σ]
    exact mem_image_of_mem _ hx
  have hj := congrFun (external_act origin line origin_stable stable_line values_axis_act k σ x) (i,0)
  change AffineLine.coord _ = σ (AffineLine.coord (origin.slot line k i x)) at hj
  exact (congrArg jInvariant hj).trans ((map_jInvariant σ.toRingEquiv _).symm.trans (σ.fix ht))

theorem omitted_slot {Y : Subvariety (power k).X} (hy : (Y : Set (power k).X) ⊆ graph a c)
    (hd : sdim Y = 1) (i : Fin k) : (origin.slot line k i '' (Y : Set (power k).X))ᶜ.Finite := by
  let h := origin.slot_regular line k i
  have hf (z : line.X) : (ProjectiveModel.fiberIn (origin.slot line k i) Y z).Finite := by
    apply (finite_j_fiber (a:=a) (c:=c) i (jInvariant (AffineLine.coord z))).subset
    rintro x ⟨hx,he⟩
    exact ⟨hy hx,congrArg (jInvariant ∘ AffineLine.coord) he⟩
  have he : sdim (h.imageClosure Y) = 1 := (h.dimension_of_finite_fiberIn Y hf).trans hd
  have hw : h.imageClosure Y = whole line.X := by
    by_contra hn
    have ht := sdim_strictMono line.smooth.1 (lt_of_le_of_ne (le_whole _) hn)
    rw [he,AffineLine.sdim_whole twice] at ht
    exact lt_irrefl _ ht
  have ht := h.finite_omitted_of_image_dim Y he.le
  rw [hw] at ht
  exact ht.subset fun x hx => ⟨mem_univ x,hx⟩

end
end ZilberPink.Legendre.ModularValuation
