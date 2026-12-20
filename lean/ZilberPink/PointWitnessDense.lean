import ZilberPink.PointWitnessClasses
import ZilberPink.SMChosen

/-!
# Bounded tensors changing Hodge type on a smooth base

The finite list of tensor formats can be arbitrary. A bound on
self-pairing is enough even for sequences leaving compact sets.
-/

namespace ZilberPink.Coordinates.PointWitness

open Set Tensor PointSeparator
noncomputable section
variable {S : ModelObj} {r : ℕ} (V : Variation S.M r)

def HasExtra (F : Finset (ℕ × ℕ)) (x : S.X) (H : ℝ) : Prop :=
  ∃ (m k : ℕ) (p : ℤ) (v : Word r m k → ℂ), (m,k) ∈ F ∧
    v ∈ hodgeVectors V.weight V.label (V.H x x) m k p ∧ v ≠ 0 ∧
    ¬ S.M.Near x (fun y => Balanced V.weight V.label (V.H x y) v) ∧ (pair m k (V.Q x) v v).re ≤ H

private theorem enters (x z : S.X) {m k K : ℕ} {p : ℤ} {v : Word r m k → ℂ}
    (hv : v ∈ hodgeVectors V.weight V.label (V.H x x) m k p) (hn : v ≠ 0)
    (he : ¬ S.M.Near x (fun y => Balanced V.weight V.label (V.H x y) v)) (hb : (pair m k (V.Q x) v v).re ≤ K) :
    x ∈ extra (V.based S.smooth z) (V.genericGroup z) m k K := by
  let W := V.based S.smooth z
  let G := V.genericGroup z
  have hg : ¬V.genericGroup x ⊆ stabilizer v := fun ht => he ((generic_iff V x hv.1 hn hv.2.2).mp ht)
  obtain ⟨γ,hγ⟩ := V.exists_referenceTransport z x
  let e := V.transportChange γ
  let u := (rho m k e.l).mulVec v
  have hB : W.H x x = e.l * V.H x x := by
    change (V.based S.smooth z).H x x = _
    rw [V.based_H,← hγ]
  have hu : u ∈ hodgeVectors W.weight W.label (W.H x x) m k p := by
    rw [hB]
    exact (image_hodgeVectors e (V.transportChange_integral γ) _ _ _ _ _ _).subset ⟨v,hv,rfl⟩
  have hh : ¬ G ⊆ stabilizer u := fun hi => hg fun T hT =>
    (stabilizer_change e T).mp (hi (V.transport_maps_genericGroup γ hT))
  have hbound : (pair m k (W.Q x) u u).re ≤ K := by
    rw [show W.Q x = V.Q z from V.based_Q S.smooth z x]
    exact (congrArg Complex.re (pair_isometry m k (V.transportChange_isometry γ) v v)).le.trans hb
  exact mem_extra W G hu (change_ne e hn) hh hbound

theorem nonDense (F : Finset (ℕ × ℕ)) (H : ℝ) :
    ∃ D : Set S.X, IsClosed D ∧ D ≠ univ ∧ ∀ x, HasExtra V F x H → x ∈ D := by
  obtain ⟨z,_,hz⟩ := (V.group_isGreatest (whole S.X)).1
  let W := V.based S.smooth z
  let G := V.genericGroup z
  have hG : Normalizes W G :=
    fun _ _ _ hi hj => V.monodromy_maps_genericGroup _ _ (V.based_transition S.smooth z hi hj)
  have hZ : G ⊆ W.markedGroup z z := by
    have he : W.H z z = V.H z z := by
      change (V.based S.smooth z).H z z = _
      rw [V.based_H,V.referenceTransport_self]
      exact one_mul _
    change V.genericGroup z ⊆ pointGroup V.weight V.label (W.H z z)
    rw [V.genericGroup_eq_of_max S.smooth hz,he]
    exact Subset.rfl
  obtain ⟨K,hK⟩ := exists_nat_ge H
  let D := ⋃ t ∈ F, extra W G t.1 t.2 K
  have hd : IsClosed D := F.finite_toSet.isClosed_biUnion (fun _ _ => isClosed_extra W G hG _ _ _)
  refine ⟨D,hd,?_,?_⟩
  · intro he
    have hh : z ∈ D := he.symm ▸ mem_univ _
    obtain ⟨_,_,ht⟩ := mem_iUnion₂.mp hh
    exact notMem_extra W G hG hZ ht
  rintro x ⟨m,k,p,v,hf,hv,hn,he,hb⟩
  exact mem_iUnion₂.mpr ⟨(m,k),hf,enters V x z hv hn he (hb.trans hK)⟩

end
end ZilberPink.Coordinates.PointWitness
