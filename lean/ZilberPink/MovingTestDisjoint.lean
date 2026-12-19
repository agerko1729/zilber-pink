import ZilberPink.MovingTestJump
import ZilberPink.MovingTestOpposite
import ZilberPink.ACZLead

/-! # Disjointness of opposite Hodge steps on a graded piece -/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix Module WeightEstimate

noncomputable section

variable {r : ℕ} {N L B : Mat r} (D : Chains N) {a : Fin r → ℤ}
    {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem Relations.opposed_jump (h : Relations w a Q B N D.Y) (hl : Leading D a L B)
    {k p q : ℤ} (he : w+k < p+q) :
    D.jump (stepSpace a L p) k + D.jump (stepSpace a L q) k ≤ D.jump ⊤ k := by
  let U := D.gradedSpace (stepSpace a L p) k
  let W := D.gradedSpace (stepSpace a L q) k
  have hi : U ⊓ bar W = ⊥ := by
    apply bot_unique
    rintro x ⟨⟨v,⟨hv,hv'⟩,hx⟩,hy⟩
    change star x ∈ W at hy
    obtain ⟨u,⟨hu,hu'⟩,hy⟩ := hy
    change (D.project k).mulVec v = x at hx
    change (D.project k).mulVec u = star x at hy
    have hs : star v - u ∈ D.level (k-1) := by
      apply D.mem_prev k ((D.level k).sub_mem (level_star D h.n.1 hv') hu')
      rw [mulVec_sub,← star_project D h.n.1,hx,hy,sub_self]
    have hv'' := h.prev D hl hv' (Submodule.mem_sup_left hv)
      (Submodule.mem_sup.mpr ⟨u,hu,star v - u,hs,by abel⟩) he
    exact hx.symm.trans (D.project_above ((D.mem_level _ _).mp hv'') (by omega))
  have hm : U ⊔ bar W ≤ D.gradedSpace ⊤ k := by
    refine sup_le (D.gradedSpace_le _ _) fun x hx => ?_
    have ht := (D.mem_gradedSpace_top k (star x)).mp (D.gradedSpace_le _ _ hx)
    refine (D.mem_gradedSpace_top _ _).mpr fun s hs => ?_
    have hz := ht s hs
    rwa [← D.real_coord h.n.1,star_eq_zero] at hz
  have hr := Submodule.finrank_mono hm
  have hh := Submodule.finrank_sup_add_finrank_inf_eq U (bar W)
  rw [hi,finrank_bot,add_zero,finrank_bar] at hh
  rw [D.jump_eq,D.jump_eq,D.jump_eq]
  change (finrank ℂ U : ℤ) + finrank ℂ W ≤ _
  omega

end
end ZilberPink.Coordinates.SplitLimit
