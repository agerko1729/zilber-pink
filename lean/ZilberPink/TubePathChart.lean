import ZilberPink.TubePathAvoid

/-!
# Local product coordinates in the complement of the punctures
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

def ordinary : Set (B × ℂ) := {u | u.2 ∈ punctured (D.X u.1).P}

theorem open_ordinary : IsOpen D.ordinary := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨y,z⟩ hz
  obtain ⟨ρ,hρ,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_punctured (D.X y).P).mem_nhds hz)
  filter_upwards [(continuous_fst.tendsto (y,z)).eventually (D.near_avoids Metric.isClosed_closedBall hs),
    (continuous_snd.tendsto (y,z)).eventually (Metric.closedBall_mem_nhds _ hρ)] with t ht hu
  exact ht hu

open Classical in
def place (u : B × ℂ) : D.Tube := if h : u ∈ D.ordinary then ⟨u,h⟩ else D.mark u.1

theorem place_val (u : D.Tube) : D.place u.val = u := dif_pos u.property

theorem val_place {u : B × ℂ} (h : u ∈ D.ordinary) : (D.place u).val = u :=
  congrArg Subtype.val (D.place_val ⟨u,h⟩)

theorem place_continuousAt {u : B × ℂ} (h : u ∈ D.ordinary) : ContinuousAt D.place u := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  exact continuousAt_id.congr_of_eventuallyEq ((D.open_ordinary.eventually_mem h).mono fun _ ht => D.val_place ht)

end Family
end
end ZilberPink.Energy.Characters
