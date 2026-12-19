import ZilberPink.TSJointRank
import ZilberPink.MXSlots
import ZilberPink.CFTransfer

/-!
# Tensor subquotients of lists with different pure weights

A representation at each point suffices. Adjoining its
target does not change the orbit dimension. Projection
from the augmented list then gives the increment inequality
even if the representing matrices vary from point to point.
-/

namespace ZilberPink.Coordinates.PureSlot

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (L : List (PureSlot M)) (S : PureSlot M)

noncomputable def single (x : X) : JointFrame S.r (S.r * S.r) :=
  .single S.V.weight S.V.label (S.V.H x x) (S.V.polarized x x (S.V.covers x)).basis

def Represents : Prop := ∀ x, (frame x L).Represents (S.single x)

/-- The ambient tensors are taken on the direct sum of the
list with the simultaneous Hodge action. Different rational
subquotients or tensor expressions may be used at different points. -/
def TensorSubquotient : Prop :=
  ∀ x, ∃ (t : ℕ) (T : TensorExpr (rank L) t) (P : RationalSubquotient t S.r),
    ∀ z ≠ 0, P.Intertwines (T.action ((frame x L).torus z)) ((S.single x).torus z)

variable {L S}

theorem TensorSubquotient.represents (h : TensorSubquotient L S) : Represents L S := by
  intro x
  obtain ⟨t, T, P, hp⟩ := h x
  exact (frame x L).represents_of_tensor (S.single x) T P hp

theorem Represents.adjoin_le (h : Represents L S) (x : X) :
    (frame x (S :: L)).orbitRank ≤ (frame x L).orbitRank :=
  ((h x).plus (frame x L).represents_self).orbit_le

variable [IrreducibleSpace X]

theorem le_cons (L : List (PureSlot M)) (S : PureSlot M) (Z : Subvariety X) :
    a L Z ≤ a (S :: L) Z := by
  rw [a_eq_endSum, a_eq_endSum]
  exact (S.End.V.directSum_quotient_right (endSum L).V (S.End.weight.trans (endSum L).weight.symm)).orbit_le Z

theorem Represents.adjoin (h : Represents L S) (Z : Subvariety X) : a (S :: L) Z = a L Z := by
  refine le_antisymm ?_ (le_cons L S Z)
  rw [a_eq_endSum, a_eq_endSum]
  obtain ⟨x, hx, he⟩ := (endSum_isGreatest (S :: L) Z).1
  rw [← he]
  exact (h.adjoin_le x).trans ((endSum_isGreatest L Z).2 ⟨x, hx, rfl⟩)

theorem Represents.increment (h : Represents L S) (hs : M.Smooth) {Z Y : Subvariety X} (hle : Z ≤ Y) :
    a L Z - S.V.data.a Z ≤ a L Y - S.V.data.a Y := by
  rw [← h.adjoin Z, ← h.adjoin Y, a_eq_endSum, a_eq_endSum,
    ← S.V.endomorphisms_orbit Z, ← S.V.endomorphisms_orbit Y]
  exact (S.End.V.directSum_quotient_left (endSum L).V
    (S.End.weight.trans (endSum L).weight.symm)).increment hs hle

theorem Represents.optima_subset (h : Represents L S) (hs : M.Smooth) (A : Set (Subvariety X)) :
    optima S.V.data.e A ⊆ optima (endSum L).V.data.e A := by
  apply optima_subset_of_increments
  intro Z _ Y _ hlt
  have hi := h.increment hs hlt.le
  simp only [a_eq_endSum] at hi
  change (S.V.data.a Y - sdim Y) - (S.V.data.a Z - sdim Z) ≤
    ((endSum L).V.data.a Y - sdim Y) - ((endSum L).V.data.a Z - sdim Z)
  omega

theorem TensorSubquotient.finiteOptima (h : TensorSubquotient L S) (hs : M.Smooth)
    (hf : (endSum L).V.FiniteOptima) : S.V.FiniteOptima :=
  fun A hA => (hf A hA).subset (h.represents.optima_subset hs (inside A))

end ZilberPink.Coordinates.PureSlot
