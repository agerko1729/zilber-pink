import ZilberPink.GroupRigidityLocal
import ZilberPink.ScottCompact

/-! Fixed-vector conditions over a field embedding are closed in the source field. -/

namespace ZilberPink.GroupRigidity

open Set Filter Function Matrix Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open Arithmetic
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] (f : K →+* ℂ)

theorem isClosed_fixed (x : Vec r) : IsClosed {T : Square K r | (T.map f).mulVec x = x} := by
  let U : Submodule K (Square K r) := {
    carrier := {T | (T.map f).mulVec x = 0}
    zero_mem' := by simp
    add_mem' := by
      intro A B hA hB
      change ((A+B).map f).mulVec x = 0
      rw [Matrix.map_add _ f.map_add,add_mulVec,hA,hB,add_zero]
    smul_mem' := by
      intro a T hT
      have he : (a • T).map f = f a • T.map f := Matrix.ext fun i j => map_mul f a (T i j)
      change ((a • T).map f).mulVec x = 0
      rw [he,smul_mulVec,hT,smul_zero] }
  have he : {T : Square K r | (T.map f).mulVec x = x} =
      (fun T => T - 1) ⁻¹' (U : Set (Square K r)) := by
    ext T
    change _ ↔ (f.mapMatrix (T-1)).mulVec x = 0
    rw [map_sub,map_one,sub_mulVec,one_mulVec,sub_eq_zero]
    rfl
  rw [he]
  exact U.closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)

theorem rank_of_fixed {A B : Mat r} (h : ∀ x, A.mulVec x = x → B.mulVec x = x) :
    (B-1).rank ≤ (A-1).rank := by
  have hk : (A-1).mulVecLin.ker ≤ (B-1).mulVecLin.ker := by
    intro v hv
    change (A-1).mulVec v = 0 at hv
    change (B-1).mulVec v = 0
    rw [sub_mulVec,one_mulVec,sub_eq_zero] at hv ⊢
    exact h v hv
  have hr := Submodule.finrank_mono hk
  have ha := (A-1).mulVecLin.finrank_range_add_finrank_ker
  have hb := (B-1).mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  omega

theorem rank_of_closure {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] (ρ : G →* Square K r) (hc : Continuous ρ) {a b : G}
    (h : b ∈ closure {u : G | ∃ (k : ℕ) (v : G), u = v*a^k*v⁻¹}) :
    ((ρ b).map f - 1).rank ≤ ((ρ a).map f - 1).rank := by
  obtain ⟨v,w,hw,rfl⟩ := Scott.conj_of_closure h
  let τ := f.mapMatrix.toMonoidHom.comp ρ
  have hs : Fuchsian.Physical.Similar (τ w) (τ (v*w*v⁻¹)) :=
    ⟨τ v,((isUnit_iff_isUnit_det _).mp ((Group.isUnit v).map τ)).ne_zero,
      by rw [←map_mul,inv_mul_cancel_right,map_mul]⟩
  change (τ (v*w*v⁻¹)-1).rank ≤ (τ a-1).rank
  rw [←rank_eq hs]
  refine rank_of_fixed fun x hx => ?_
  refine closure_minimal ?_ ((isClosed_fixed f x).preimage hc) hw
  rintro _ ⟨k,rfl⟩
  change (τ (a^k)).mulVec x = x
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',map_mul,←mulVec_mulVec,ih,hx]

end
end ZilberPink.GroupRigidity
