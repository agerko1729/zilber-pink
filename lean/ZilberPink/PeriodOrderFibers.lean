import ZilberPink.PeriodSliceFibers
import ZilberPink.ConstantPeriodImage

/-!
# Local fiber refinement from the algebraic subvarieties contracted by a period map
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

/-- Every irreducible algebraic subvariety collapsed by W is
collapsed by V. -/
def ContractsWith (V : Variation M r) {s : ℕ} (W : Variation M s) : Prop :=
  ∀ Y, W.data.p Y = 0 → V.data.p Y = 0

theorem near_monodromy_flag (V : Variation M r) (hs : M.Smooth) (x : X) :
    M.Near x (fun y => V.chosenPeriodMap (z := x) le_rfl y = V.chosenPeriodMap (z := x) le_rfl x ↔
      y ∈ V.flagFiber x x) := by
  have ht := V.near_polarizedPeriod_eq_iff (le_refl (V.monodromyGroup x))
    (fun _ ⟨γ,hγ⟩ => hγ ▸ V.transportChange_isometry γ)
    (fun _ ⟨γ,hγ⟩ => hγ ▸ V.transportChange_integral γ) hs (V.covers x)
  refine ht.mono fun y hy => ?_
  rw [← V.hodgePeriodMap_eq_iff hs le_rfl]
  exact ⟨fun h => hy.mp (congrArg Subtype.val h),fun h => Subtype.ext (hy.mpr h)⟩

variable {s : ℕ} {W : Variation M s}

theorem ContractsWith.fibers (h : V.ContractsWith W) (hs : M.Smooth) (x : X) :
    M.Near x (fun y => y ∈ W.flagFiber x x → y ∈ V.flagFiber x x) := by
  letI := M.noetherian
  letI := M.t1
  let P := W.chosenPeriodMap (z := x) le_rfl
  let S := {y | P y = P x}
  have hc : IsClosed S := PeriodSymmetry.isClosed_coincident M.regular_id (M.regular_const M x)
    hs W hs le_rfl (W.monodromy_domainLevel hs x)
  let I := {Y ∈ maximalMembers (inside S) | x ∉ (Y : Set X)}
  have hf : I.Finite := (finite_maximalMembers_inside hc).subset fun _ h' => h'.1
  have hd : IsClosed (locus I) := hf.isClosed_biUnion fun Y _ => Y.isClosed
  have hx : x ∉ locus I := by
    intro hx
    obtain ⟨Y,hY,hu⟩ := mem_iUnion₂.mp hx
    exact hY.2 hu
  have hn := M.near_of_isOpen hd.isOpen_compl hx
  refine (hn.and ((V.near_monodromy_flag hs x).and (W.near_monodromy_flag hs x))).mono fun y hy hr => ?_
  have ht : y ∈ S := hy.2.2.mpr hr
  obtain ⟨Y,hY,hle⟩ := exists_maximal_inside hc (Z := ZilberPink.point y) (singleton_subset_iff.mpr ht)
  have hw : x ∈ (Y : Set X) := by
    by_contra ha
    exact hy.1 (mem_iUnion₂.mpr ⟨Y,⟨hY,ha⟩,hle rfl⟩)
  have hu : W.data.p Y = 0 := W.period_eq_zero_of_chosenPeriodMap_constant (z := x) le_rfl
    (fun _ ha _ hb => (hY.1 ha).trans (hY.1 hb).symm)
  exact hy.2.1.mp (V.chosenPeriodMap_constant_on le_rfl hs (h Y hu) (hle rfl) hw)
end
end ZilberPink.Coordinates.Variation
