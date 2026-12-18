import Mathlib.Topology.KrullDimension
import ZilberPink.Defect

/-!
# Irreducible closed sets in the Zariski topology

The topological space in this file carries the Zariski topology. The analytic
topology used to compute period ranks is kept separate. A subvariety always
has at least one point. Its source dimension is the height in the partial
order of nonempty irreducible closed sets.
-/

namespace ZilberPink

open Set

/-- Reduced irreducible closed subvarieties, specified by their points. -/
abbrev Subvariety (X : Type*) [TopologicalSpace X] :=
  TopologicalSpace.IrreducibleCloseds X

variable {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]

/-- Whole base, an eligible irreducible closed set. -/
def whole (X : Type*) [TopologicalSpace X] [IrreducibleSpace X] : Subvariety X :=
  ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩

theorem le_whole (Z : Subvariety X) : Z ≤ whole X := fun _ _ => Set.mem_univ _

/-- Closed sets used as inputs need not be irreducible. -/
def inside (A : Set X) : Set (Subvariety X) := {Z | (Z : Set X) ⊆ A}

/-- Source dimension. Use only when the height of the whole space is finite. -/
noncomputable def sdim (Z : Subvariety X) : ℤ := (Order.height Z).toNat

theorem sdim_strictMono (hfin : Order.height (whole X) < ⊤) :
    StrictMono (sdim (X := X)) := by
  intro Z Y h
  have hY := lt_of_le_of_lt (Order.height_mono (le_whole Y)) hfin
  have hZ := lt_of_le_of_lt (Order.height_mono (le_whole Z)) hfin
  have hlt := Order.height_strictMono h hZ
  have hn : (Order.height Z).toNat < (Order.height Y).toNat := by
    apply lt_of_not_ge
    intro hbad
    have bad : ((Order.height Y).toNat : ℕ∞) ≤ ((Order.height Z).toNat : ℕ∞) :=
      Nat.cast_le.mpr hbad
    rw [ENat.coe_toNat hY.ne, ENat.coe_toNat hZ.ne] at bad
    exact (not_le_of_gt hlt) bad
  exact Int.ofNat_lt.mpr hn

/-- Union of the members of a class. -/
def locus (U : Set (Subvariety X)) : Set X := ⋃ Z ∈ U, (Z : Set X)

/-- The requested finite-union conclusion. The members in the finite list
must themselves belong to the class. -/
def FiniteLocus (U : Set (Subvariety X)) : Prop :=
  (maximalMembers U).Finite ∧ locus U = locus (maximalMembers U) ∧ IsClosed (locus U)

theorem finiteLocus_of_finite_max (hfin : Order.height (whole X) < ⊤)
    (U : Set (Subvariety X)) (hmax : (maximalMembers U).Finite) :
    FiniteLocus U := by
  have inc := sdim_strictMono hfin
  have heq : locus U = locus (maximalMembers U) := by
    ext t
    simp only [locus, Set.mem_iUnion]
    constructor
    · rintro ⟨Z, hZ, ht⟩
      obtain ⟨Y, hY, hZY⟩ :=
        exists_maximal_above sdim U (sdim (whole X))
          (fun Z _ => inc.monotone (le_whole Z)) (fun _ _ _ _ h => inc h) hZ
      exact ⟨Y, hY, hZY ht⟩
    · rintro ⟨Y, hY, ht⟩
      exact ⟨Y, hY.1, ht⟩
  refine ⟨hmax, heq, ?_⟩
  rw [heq]
  exact hmax.isClosed_biUnion (fun Z _ => Z.isClosed)

/-- Both numerical and combined finiteness, on an arbitrary closed input
for the second class. Algebraicity of the singular preimage is a separate
issue in applying this to a period map. -/
def LocusConclusion {β : Type*} (D : Data (Subvariety X) β) (A : Set X) : Prop :=
  FiniteLocus D.numerical ∧ FiniteLocus (D.atypical (inside A))

theorem locusConclusion_of_optima {β : Type*} {D : Data (Subvariety X) β}
    (hfin : Order.height (whole X) < ⊤) (h : D.Bounds) (A : Set X)
    (hS : (optima D.e Set.univ).Finite) (hA : (optima D.e (inside A)).Finite) :
    LocusConclusion D A := by
  obtain ⟨hn, ha⟩ := Data.finite_maxima h (inside A) hS hA
  exact ⟨finiteLocus_of_finite_max hfin _ hn, finiteLocus_of_finite_max hfin _ ha⟩

/-- Unconditional combinatorial case of constant generic groups. -/
theorem locusConclusion_of_constant_group {β : Type*} {D : Data (Subvariety X) β}
    (hfin : Order.height (whole X) < ⊤)
    (hg : ∀ Z, D.g Z = D.g (whole X)) (A : Set X) : LocusConclusion D A := by
  have hf : D.special.Finite := (Set.finite_singleton (whole X)).subset (by
    intro Z hZ
    apply Set.mem_singleton_iff.mpr
    by_contra hne
    exact hZ (whole X) (lt_of_le_of_ne (le_whole Z) hne) (hg Z).symm)
  constructor
  · exact finiteLocus_of_finite_max hfin _ (hf.subset (fun _ hZ => hZ.1.1))
  · apply finiteLocus_of_finite_max hfin
    apply hf.subset
    rintro Z ⟨hZ | hZ, _⟩
    · exact hZ.1
    · exact hZ.1

end ZilberPink
