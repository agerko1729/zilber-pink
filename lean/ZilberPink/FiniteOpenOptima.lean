import ZilberPink.FiniteOpenComponents
import ZilberPink.DirectImageQuotient
import ZilberPink.PeriodOrderRepresentation
import ZilberPink.TRProjection

/-!
# Finiteness on the whole base of a finite covering
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.RegularInCharts

variable {A B : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

variable (ho : IsOpenMap hf.onPoints) (hh : ∀ y, (f ⁻¹' {y}).Finite)
include ho hh

theorem liftsDimensions_open_finite (Z : Subvariety A.X) : hf.LiftsDimensions (whole A.X) Z := by
  letI := A.M.noetherian
  intro C hC _
  have hz : Z ∈ inside (f ⁻¹' (C : Set B.X)) := fun x hx => hC (subset_closure ⟨x,hx,rfl⟩)
  obtain ⟨W,hW,hle⟩ := exists_maximal_inside (C.isClosed.preimage hf.continuous) hz
  have he := hf.component_dominates_of_open ho hW
  refine ⟨W,hle,le_whole W,he.le,?_⟩
  rw [← he,hf.sdim_imageClosure_of_finite_fibers hh,hf.sdim_imageClosure_of_finite_fibers hh]

variable {r : ℕ}

theorem finite_whole_of_open_finite (hs : Surjective f) (V : Variation B.M r)
    (h : (optima V.data.e (inside univ)).Finite) :
    (optima (V.pullback hf).data.e (inside univ)).Finite := by
  letI := A.M.noetherian
  let F := fun C : Subvariety B.X => maximalMembers (inside (univ ∩ f ⁻¹' (C : Set B.X)))
  have ht : (⋃ C ∈ optima V.data.e (inside univ), F C).Finite :=
    h.biUnion (fun C _ => finite_maximalMembers_inside (isClosed_univ.inter (C.isClosed.preimage hf.continuous)))
  refine ht.subset fun Z hz => ?_
  have hr := hf.optimal_image V B.smooth hz (hf.liftsDimensions_open_finite ho hh Z)
  rw [hf.imageClosure_whole hs.denseRange] at hr
  exact mem_iUnion₂.mpr ⟨hf.imageClosure Z,hr,hf.optimal_component V B.smooth (Y := whole A.X) hz⟩

theorem finite_whole_of_induced (hs : Surjective f) {q : ℕ} (C : DirectImage.Charts hf q)
    (V : Variation A.M r) (h : (optima (C.push V).data.e (inside univ)).Finite) :
    (optima V.data.e (inside univ)).Finite :=
  (hf.finite_whole_of_open_finite ho hh hs _ h).subset
    ((C.quotient V).representation.optima_subset A.smooth _)

end ProjectiveModel.RegularInCharts
end
end ZilberPink.Coordinates
