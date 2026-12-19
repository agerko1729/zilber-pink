import ZilberPink.AVEmbedding
import ZilberPink.MTDirectProjection

/-!
# Joining the columns of two integral inclusions

Disjoint subspaces give a rational injection of their direct
sum. The sum of the two integral sublattices need not be
saturated in the ambient lattice.
-/

namespace ZilberPink.Coordinates.IntegralEmbedding

open HodgeSum

variable {r s t : ℕ} (E : IntegralEmbedding r s) (F : IntegralEmbedding r t)

/-- The matrix of the sum of the two inclusions. -/
def joinColumns : Matrix (Fin r) (Fin (s + t)) ℂ := fun i => Fin.append (E.A i) (F.A i)

theorem rational_joinColumns (σ : ℂ ≃+* ℂ) : (E.joinColumns F).map σ = E.joinColumns F := by
  ext i j
  induction j using Fin.addCases with
  | left j =>
    simpa only [Matrix.map_apply, joinColumns, Fin.append_left] using congrFun (congrFun (E.rational_A σ) i) j
  | right j =>
    simpa only [Matrix.map_apply, joinColumns, Fin.append_right] using congrFun (congrFun (F.rational_A σ) i) j

theorem joinColumns_mulVec (v : Vec (s + t)) :
    (E.joinColumns F).mulVec v = E.A.mulVec (left v) + F.A.mulVec (right v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, joinColumns, left, right]

theorem range_joinColumns : (E.joinColumns F).mulVecLin.range = E.space ⊔ F.space := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, E.mem_space _, _, F.mem_space _, (E.joinColumns_mulVec F u).symm⟩
  · intro h
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, he⟩ := Submodule.mem_sup.mp h
    refine ⟨Fin.append u w, ?_⟩
    change (E.joinColumns F).mulVec _ = _
    rw [joinColumns_mulVec, left_append, right_append]
    exact he

theorem injective_joinColumns (hd : Disjoint E.space F.space) : Function.Injective (E.joinColumns F).mulVec := by
  intro u v he
  rw [joinColumns_mulVec, joinColumns_mulVec] at he
  have hdif : E.A.mulVec (left u) - E.A.mulVec (left v) = F.A.mulVec (right v) - F.A.mulVec (right u) := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm (F.A.mulVec (right v))]
    exact he
  have hz : E.A.mulVec (left u) - E.A.mulVec (left v) ∈ (⊥ : Submodule ℂ (Vec r)) :=
    hd.le_bot ⟨E.space.sub_mem (E.mem_space _) (E.mem_space _), hdif.symm ▸ F.space.sub_mem (F.mem_space _) (F.mem_space _)⟩
  have hl := sub_eq_zero.mp (show _ = 0 from hz)
  rw [hl] at he
  exact ext_vec (E.injective hl) (F.injective (add_left_cancel he))

theorem compatible_joinColumns {a : Fin r → ℤ} {b : Fin s → ℤ} {c : Fin t → ℤ}
    {A : Mat r} {B : Mat s} {C : Mat t} (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (hE : E.Compatible a A b B) (hF : F.Compatible a A c C) :
    WeightZeroMap (E.joinColumns F) (Fin.append b c) (block B C) a A := by
  intro z hz
  rw [torus_block _ _ _ hB hC]
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, joinColumns_mulVec, joinColumns_mulVec,
    left_mulVec, right_mulVec, Matrix.mulVec_add]
  simp only [Matrix.mulVec_mulVec, hE z hz, hF z hz]

end ZilberPink.Coordinates.IntegralEmbedding
