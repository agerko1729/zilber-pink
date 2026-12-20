import ZilberPink.CodimensionTestFiber
import ZilberPink.CodimensionTestFinite

/-!
# Period and source codimension tests for a fixed variation
-/

namespace ZilberPink.Coordinates.CodimensionTest

open Set TopologicalSpace
noncomputable section
variable {A : ModelObj} {r d : ℕ} (V : Variation A.M r)

def periodDrops (d : ℕ) (Y : Subvariety A.X) : Set (Subvariety A.X) :=
  {Z | Z ≤ Y ∧ V.data.p Y ≤ V.data.p Z + d ∧ V.data.δ Z < V.data.δ Y}

def PeriodMembers (d : ℕ) (Y : Subvariety A.X) : Set (Subvariety A.X) :=
  {Z ∈ optima V.data.δ (inside (Y : Set A.X)) | V.data.p Y ≤ V.data.p Z + d}

def FinitePeriod (d : ℕ) : Prop := ∀ Y, (PeriodMembers V d Y).Finite

def PeriodBounds (d : ℕ) : Prop :=
  ∀ Y : Subvariety A.X, ∃ D : Set A.X, IsClosed D ∧ ¬ (Y : Set A.X) ⊆ D ∧
    ∀ Z ≤ Y, V.data.p Y ≤ V.data.p Z + d → V.data.δ Z < V.data.δ Y → (Z : Set A.X) ⊆ D

def PeriodInputs (d : ℕ) : Prop :=
  ∀ Y : Subvariety A.X, V.data.p Y ≤ d → (optima V.data.e (inside (Y : Set A.X))).Finite

theorem periodMembers_subset (d : ℕ) (Y : Subvariety A.X) :
    PeriodMembers V d Y ⊆ members V d Y := by
  rintro Z ⟨hz,hd⟩
  have h := relative_fiber V (show Z ≤ Y from hz.1) (orbit_growth_period hz Subset.rfl)
  exact ⟨period_optima_subset V _ hz,by omega⟩

variable {V}

theorem FiniteOptima.period (h : FiniteOptima V d) : FinitePeriod V d :=
  fun Y => (h Y).subset (periodMembers_subset V d Y)

theorem maximal_periodDrops {Y : Subvariety A.X} {Q : Subvariety A.X → Prop}
    (hQ : ∀ Z W, Z ≤ W → Q Z → Q W) :
    maximalMembers {Z ∈ periodDrops V d Y | Q Z} ⊆ PeriodMembers V d Y := by
  rintro Z ⟨⟨⟨hz,hd,he⟩,hq⟩,hm⟩
  refine ⟨⟨hz,fun W hw hl => lt_of_not_ge fun hh => ?_⟩,hd⟩
  have hp := V.period_mono hl.le
  exact hm W ⟨⟨hw,by omega,hh.trans_lt he⟩,hQ _ _ hl.le hq⟩ hl

theorem FinitePeriod.union (h : FinitePeriod V d) (Y : Subvariety A.X) : FiniteUnion (periodDrops V d Y) := by
  have he : {Z ∈ periodDrops V d Y | True} = periodDrops V d Y := by ext; simp
  apply (finiteUnion_iff_maximal A.smooth.1).mpr
  rw [←he]
  exact (h Y).subset (maximal_periodDrops (fun _ _ _ _ => trivial))

theorem periodBounds_of_union (h : ∀ Y, FiniteUnion (periodDrops V d Y)) : PeriodBounds V d := by
  classical
  intro Y
  obtain ⟨T,hT,ht,he⟩ := h Y
  let S := (fun Z : Subvariety A.X => (Z : Set A.X)) '' T
  have hs : S.Finite := ht.image _
  have hc : ∀ C ∈ S, IsClosed C := by rintro _ ⟨W,_,rfl⟩;exact W.isClosed
  refine ⟨⋃₀ S,?_,?_,fun Z hz hd hh x hx => ?_⟩
  · rw [sUnion_eq_biUnion]
    exact hs.isClosed_biUnion hc
  · intro hh
    have hu : (Y : Set A.X) ⊆ ⋃₀ (hs.toFinset : Set (Set A.X)) := by rwa [hs.coe_toFinset]
    obtain ⟨C,hC,hy⟩ := isIrreducible_iff_sUnion_isClosed.mp Y.isIrreducible hs.toFinset
      (fun C hh => hc C (hs.mem_toFinset.mp hh)) hu
    obtain ⟨W,hw,rfl⟩ := hs.mem_toFinset.mp hC
    exact (hT hw).2.2.ne (congrArg V.data.δ (le_antisymm (hT hw).1 hy))
  have ht : x ∈ locus (periodDrops V d Y) := mem_iUnion₂.mpr ⟨Z,⟨hz,hd,hh⟩,hx⟩
  obtain ⟨W,hw,hx⟩ := mem_iUnion₂.mp (he ▸ ht)
  exact ⟨W,⟨W,hw,rfl⟩,hx⟩

theorem FinitePeriod.bounds (h : FinitePeriod V d) : PeriodBounds V d := periodBounds_of_union h.union

theorem PeriodBounds.finite_input (h : PeriodBounds V d) {T : Set A.X} (hc : IsClosed T)
    (hp : ∀ Y ∈ inside T, V.data.p Y ≤ d) : (optima V.data.e (inside T)).Finite := by
  letI := A.M.noetherian
  apply finite_optima_of_local_drops hc
  intro Y hY
  obtain ⟨P⟩ := A.exists_smoothPiece Y
  apply P.source_drops_of_nondense
  obtain ⟨D,hD,hn,hb⟩ := h Y
  let U := V.pullback P.regular
  have he (Z : Subvariety P.B.X) : U.data.δ Z = V.data.δ (P.regular.imageClosure Z) := by
    unfold Data.δ
    rw [(V.pullback_ranks P.regular A.smooth Z).2,V.pullback_period P.regular A.smooth Z]
  have hl : locus U.data.numerical ⊆ P.val ⁻¹' D := by
    rintro x hx
    obtain ⟨Z,⟨_,hz⟩,hxZ⟩ := mem_iUnion₂.mp hx
    change U.data.δ Z < U.data.δ (whole P.B.X) at hz
    rw [he,he,P.image_of_whole] at hz
    let W := P.regular.imageClosure Z
    have hle : W ≤ Y := by
      change closure (P.val '' (Z : Set P.B.X)) ⊆ (Y : Set A.X)
      rw [← P.closure_range]
      exact closure_mono (image_subset_range _ _)
    have hy := hp Y hY
    have hw : 0 ≤ V.data.p W := Int.natCast_nonneg _
    exact hb W hle (by omega) hz (subset_closure ⟨x,hxZ,rfl⟩)
  intro h'
  have hsub := closure_minimal hl (hD.preimage P.regular.continuous)
  rw [h'] at hsub
  apply hn
  rw [←P.closure_range]
  exact closure_minimal (by rintro _ ⟨x,rfl⟩;exact hsub (mem_univ x)) hD

theorem PeriodBounds.inputs (h : PeriodBounds V d) : PeriodInputs V d :=
  fun Y hd => h.finite_input Y.isClosed (fun _ hz => (V.period_mono hz).trans hd)

theorem PeriodInputs.inputs (h : PeriodInputs V d) : ShortPower.Inputs d V :=
  fun Y hd => h Y ((V.period_le_sdim Y).trans hd)

theorem inputs_iff_finitePeriod : ShortPower.Inputs d V ↔ FinitePeriod V d :=
  ⟨fun h => (inputs_iff_finite.mp h).period,fun h => h.bounds.inputs.inputs⟩

theorem inputs_iff_periodBounds : ShortPower.Inputs d V ↔ PeriodBounds V d :=
  ⟨fun h => (inputs_iff_finitePeriod.mp h).bounds,fun h => h.inputs.inputs⟩

theorem inputs_iff_periodInputs : ShortPower.Inputs d V ↔ PeriodInputs V d :=
  ⟨fun h => (inputs_iff_periodBounds.mp h).inputs,PeriodInputs.inputs⟩

theorem inputs_iff_periodUnion : ShortPower.Inputs d V ↔ ∀ Y, FiniteUnion (periodDrops V d Y) :=
  ⟨fun h => (inputs_iff_finitePeriod.mp h).union,fun h => (periodBounds_of_union h).inputs.inputs⟩

theorem finite_iff_finitePeriod : FiniteOptima V d ↔ FinitePeriod V d :=
  inputs_iff_finite.symm.trans inputs_iff_finitePeriod

end
end ZilberPink.Coordinates.CodimensionTest
