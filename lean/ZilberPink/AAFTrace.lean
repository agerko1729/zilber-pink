import ZilberPink.ASHodge
import ZilberPink.AAFLoopSpan

/-!
# The integral trace covector in the square system

Read the lower-left diagonal in the integral embedding.
On encoded loop matrices this recovers the original trace.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set EndHodge HodgeSum Segre

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {hs : M.Smooth} (D : V.SquareSpan z hs)

def traceRow (i : Fin D.s) : ℤ := ∑ j : Fin r, D.E.entry (index (Fin.natAdd r j) (Fin.castAdd r j)) i

noncomputable def readTrace : Vec D.s →ₗ[ℂ] ℂ where
  toFun v := ∑ i, (D.traceRow i : ℂ) * v i
  map_add' v w := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm, RingHom.id_apply]

theorem read_encode {T : Mat r} (ht : T ∈ V.loopSpan z) : D.readTrace (D.encode T) = T.trace := by
  have hh (j : Fin r) : D.E.A.mulVec (D.encode T) (index (Fin.natAdd r j) (Fin.castAdd r j)) = T j j := by
    rw [D.decode_encode ht]
    change unpack (pack (homBlock T)) _ _ = _
    rw [unpack_pack, homBlock_rl]
  change (∑ i, (D.traceRow i : ℂ) * D.encode T i) = ∑ j, T j j
  simp only [traceRow, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => hh j

theorem read_hodge {t : ℂ} (ht : t ≠ 0) (v : Vec D.s) :
    D.readTrace ((torusOperator 0 D.sub.label (D.sub.H ⟨z,z⟩ ⟨z,z⟩) t).mulVec v) = D.readTrace v := by
  obtain ⟨T,hT,rfl⟩ := D.encode_surj v
  let A := torusOperator V.weight V.label (V.H z z) t
  have hn : A ∈ normalizer (V.loopSpan z) := V.torus_normalizes_span z hs ht
  have ha := hn.2 _ hT
  rw [D.torus_encode hT ht A rfl ha, D.read_encode ha, D.read_encode hT,
    Matrix.trace_mul_comm, ← mul_assoc, A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hn.1), one_mul]

end ZilberPink.Coordinates.Variation.SquareSpan
