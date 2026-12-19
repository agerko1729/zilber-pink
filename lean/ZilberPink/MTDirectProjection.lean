import ZilberPink.MTDirectSum
import ZilberPink.Constant

/-!
# Hodge projections from the direct sum

In every common patch the same two integral coordinate
projections intertwine the Hodge operators pointwise.
The construction includes a summand of rank zero.
-/

namespace ZilberPink.Coordinates

variable {r s : ℕ}

namespace MTQuotient

/-- Select coordinates along an injection, with extension by
zero as the right inverse. -/
def byIndex (e : Fin s ↪ Fin r) : MTQuotient r s where
  q := fun i j => if e i = j then 1 else 0
  sectionMap := fun i j => if i = e j then 1 else 0
  right_inv := by
    ext i j
    change (∑ k : Fin r, (if e i = k then 1 else 0) * (if k = e j then 1 else 0)) = (1 : Mat s) i j
    simp [Matrix.one_apply, e.injective.eq_iff]
  rational_q σ := by
    ext i j
    change σ (if e i = j then 1 else 0) = _
    split_ifs <;> simp_all
  rational_section σ := by
    ext i j
    change σ (if i = e j then 1 else 0) = _
    split_ifs <;> simp_all

theorem byIndex_mulVec (e : Fin s ↪ Fin r) (u : Vec r) :
    (byIndex e).q.mulVec u = u ∘ e := by
  ext i
  simp [Matrix.mulVec, dotProduct, byIndex]

end MTQuotient

namespace HodgeSum

def projLeft (r s : ℕ) : MTQuotient (r + s) r := MTQuotient.byIndex (Fin.castAddEmb s)

def projRight (r s : ℕ) : MTQuotient (r + s) s := MTQuotient.byIndex (Fin.natAddEmb r)

theorem project_left (A : Mat r) (B : Mat s) :
    (projLeft r s).q * block A B = A * (projLeft r s).q := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, projLeft, MTQuotient.byIndex_mulVec, MTQuotient.byIndex_mulVec]
  exact left_mulVec A B v

theorem project_right (A : Mat r) (B : Mat s) :
    (projRight r s).q * block A B = B * (projRight r s).q := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, projRight, MTQuotient.byIndex_mulVec, MTQuotient.byIndex_mulVec]
  exact right_mulVec A B v

theorem torus_block (w : ℤ) (a : Fin r → ℤ) (b : Fin s → ℤ) {A : Mat r} {B : Mat s}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (z : ℂ) :
    torusOperator w (Fin.append a b) (block A B) z =
      block (torusOperator w a A z) (torusOperator w b B z) := by
  have he : (block A B).det ≠ 0 := by rw [block_det]; exact mul_ne_zero hA hB
  symm
  apply (torusOperator_iff _ _ _ he z _).mpr
  rw [block_mul]
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [block_ll, block_lr, block_rl, block_rr, Fin.append_left, Fin.append_right, zero_mul]
  · exact (torusOperator_iff _ _ _ hA z _).mp rfl _ _
  · exact (torusOperator_iff _ _ _ hB z _).mp rfl _ _

end HodgeSum

namespace Variation

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s) (he : V.weight = W.weight) {i x : X}

theorem directSum_compatible_left (hx : x ∈ (V.directSum W he).patch i) :
    (HodgeSum.projLeft r s).Compatible (V.directSum W he).weight
      (V.directSum W he).label ((V.directSum W he).H i x) V.label (V.H i x) := by
  intro z _
  change (HodgeSum.projLeft r s).q * torusOperator V.weight (Fin.append V.label W.label) (HodgeSum.block (V.H i x) (W.H i x)) z = _
  rw [HodgeSum.torus_block _ _ _ (V.polarized _ _ hx.1).basis (W.polarized _ _ hx.2).basis]
  exact HodgeSum.project_left _ _

theorem directSum_compatible_right (hx : x ∈ (V.directSum W he).patch i) :
    (HodgeSum.projRight r s).Compatible (V.directSum W he).weight
      (V.directSum W he).label ((V.directSum W he).H i x) W.label (W.H i x) := by
  intro z _
  change (HodgeSum.projRight r s).q * torusOperator V.weight (Fin.append V.label W.label) (HodgeSum.block (V.H i x) (W.H i x)) z = _
  rw [HodgeSum.torus_block _ _ _ (V.polarized _ _ hx.1).basis (W.polarized _ _ hx.2).basis]
  exact HodgeSum.project_right _ _

end Variation

/-- The empty sum can be given any common weight. -/
noncomputable def emptyVariation {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    (w : ℤ) : Variation M 0 :=
  constantVariation M w 0 1 1
    { basis := by simp
      nondegenerate := by simp
      parity := fun i => Fin.elim0 i
      realForm := fun p v _ => by
        rw [Subsingleton.elim (star v) 0]
        exact zero_in_columnSpace _ _
      orthogonal := by simp [pairing]
      positive := fun _ v _ hn => (hn (Subsingleton.elim v 0)).elim }

end ZilberPink.Coordinates
