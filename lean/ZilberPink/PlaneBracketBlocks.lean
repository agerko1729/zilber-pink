import ZilberPink.PlaneBracketNilpotent

/-! The cyclic weights of a nonzero bilinear block add modulo the order of the cyclic part. -/

namespace ZilberPink.Coordinates.PlaneVariation.Operation

open Matrix HodgeMinors HodgeMinors.Residue
noncomputable section

variable {d : ℕ} {T : Mat d} (J : Operation d) (D : HodgeMinors.Residue.Data T)

def block (i j k : Fin D.m) (v : Vec d) : Mat d :=
  projection D.S i * J ((projection D.S j).mulVec v) * projection D.S k

theorem add_weights (h : J.Preserves T) {i j k : Fin D.m} {v : Vec d}
    (hn : J.block D i j k v ≠ 0) :
    j.val + k.val = i.val ∨ j.val + k.val = i.val + D.m := by
  have he : root D.m ^ (j.val+k.val) = root D.m ^ i.val := by
    apply smul_left_injective ℂ hn
    change _ • J.block D i j k v = _ • J.block D i j k v
    have hk := (h.cyclic D) ((projection D.S j).mulVec v)
    have ht := congrArg (fun B : Mat d => projection D.S i * B * projection D.S k) hk
    dsimp only at ht
    rw [mulVec_mulVec,mul_projection D.pos D.S_pow,smul_mulVec,map_smul,
      ← mul_assoc (projection D.S i) D.S,← (commute_projection (Commute.refl D.S) i).eq,
      mul_projection D.pos D.S_pow] at ht
    simp only [mul_assoc,mul_projection D.pos D.S_pow,Matrix.smul_mul,Matrix.mul_smul,smul_smul] at ht
    simpa only [pow_add,block,mul_assoc] using ht
  by_cases ht : j.val+k.val < D.m
  · exact Or.inl ((primitive D.pos).pow_inj ht i.isLt he)
  have hh : j.val+k.val-D.m < D.m := by omega
  have hw := (primitive D.pos).pow_inj hh i.isLt (show root D.m ^ (j.val+k.val-D.m) = root D.m ^ i.val by
    rw [← he,show root D.m ^ (j.val+k.val) = root D.m ^ (j.val+k.val-D.m) * root D.m ^ D.m by
      rw [← pow_add];congr 1;omega,(primitive D.pos).pow_eq_one,mul_one])
  exact Or.inr (by omega)

theorem phase_blocks (h : J.Preserves T) (z : ℂ) (v : Vec d) :
    J.transform (phase D.L z) v = ∑ i, ∑ j, ∑ k,
      Complex.exp (z*(D.eigen i - D.eigen j - D.eigen k)) • J.block D i j k v := by
  rw [D.phase_L,(h.nilphase D _).drop (phase_det _ _) _ v,
    transform,Matrix.inv_eq_left_inv (phase_neg_mul _ z),D.phase_part,D.phase_part]
  simp only [Matrix.sum_mulVec,smul_mulVec,map_sum,map_smul,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => enter [1]; rw [Matrix.mul_sum]
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show z*(D.eigen i - D.eigen j - D.eigen k) = (z*D.eigen i+ -z*D.eigen j) + -z*D.eigen k by ring,
    Complex.exp_add,Complex.exp_add,block]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  congr 1
  ring

theorem weight (h : J.Preserves T) (i j k : Fin D.m) (v : Vec d)
    (hn : J.block D i j k v ≠ 0) :
    D.eigen i - D.eigen j - D.eigen k = if j.val+k.val = i.val then 0 else -turn := by
  unfold HodgeMinors.Residue.Data.eigen
  split_ifs with ht
  · rw [← ht,Nat.cast_add]
    ring
  have he := (J.add_weights D h hn).resolve_left ht
  have hc : (j.val:ℂ) + k.val = i.val + D.m := by exact_mod_cast he
  rw [show (k.val:ℂ) = (i.val:ℂ) + D.m - j.val by linear_combination hc]
  field_simp [D.m_ne]
  ring

end
end ZilberPink.Coordinates.PlaneVariation.Operation
