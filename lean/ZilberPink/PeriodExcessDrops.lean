import ZilberPink.PeriodExcessBound
import ZilberPink.DomainGeometry

/-!
# Strict source-defect drops on a dense open give numerical exceptions
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

variable (V : Variation M r) (hs : M.Smooth)
include hs

theorem data_bounds : V.data.Bounds := bounds V hs (V.geometry_of_closed hs (V.closedTransported hs))

theorem subset_numerical_of_period_drop {Y : Subvariety X} (hd : V.data.δ Y < V.data.δ (whole X)) :
    (Y : Set X) ⊆ locus V.data.numerical := by
  have h := V.data_bounds hs
  obtain ⟨Z,hZ,hle,he⟩ := Data.exists_special h Y
  have ha := h.domain_eq hle he.symm
  have hp := V.period_mono hle
  have hz : Z ∈ V.data.numerical := ⟨hZ,lt_of_le_of_lt (sub_le_sub ha.ge hp) hd⟩
  exact fun _ hy => mem_iUnion₂.mpr ⟨Z,hz,hle hy⟩

theorem open_without_source_drop (h : closure (locus V.data.numerical) ≠ univ) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ Y : Subvariety X,
      ((Y : Set X) ∩ U).Nonempty → V.data.e (whole X) ≤ V.data.e Y := by
  obtain ⟨U,hu,hn,hr⟩ := V.exists_open_fiber_bound hs
  let A := (closure (locus V.data.numerical))ᶜ
  have ho : IsOpen A := isClosed_closure.isOpen_compl
  have ha : A.Nonempty := nonempty_compl.mpr h
  refine ⟨U ∩ A,hu.inter ho,?_ ,fun Y ⟨x,hx,hy,hz⟩ => ?_⟩
  · exact nonempty_preirreducible_inter hu ho hn ha
  have hd : V.data.δ (whole X) ≤ V.data.δ Y :=
    le_of_not_gt fun h' => hz (subset_closure (V.subset_numerical_of_period_drop hs h' hx))
  have h' := hr Y ⟨x,hx,hy⟩
  change V.data.a (whole X) - sdim (whole X) ≤ V.data.a Y - sdim Y
  unfold Data.δ at hd
  omega
end
end ZilberPink.Coordinates.Variation
