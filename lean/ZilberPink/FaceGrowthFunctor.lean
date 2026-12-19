import ZilberPink.StringGrowthChains

/-! # Functoriality and scale invariance of the weight filtration -/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Matrix Set Module

variable {r s : ℕ} {N : Mat r} {M : Mat s} (D : Chains N) (E : Chains M)

theorem level_of_killed {l : ℕ} {v : Vec r} (h : (N^(l+1)).mulVec v = 0) : v ∈ D.level l := by
  refine (D.mem_level _ _).mpr ?_
  rintro ⟨i,j⟩ hj
  obtain ⟨m,hm⟩ : ∃ m, D.l i-j.val = m+(l+1) := by
    change (l:ℤ) < (D.l i:ℤ)-2*j.val at hj
    exact ⟨D.l i-j.val-(l+1),by omega⟩
  rw [← D.dual_coord i j v,hm,pow_add,← mulVec_mulVec,h,mulVec_zero,map_zero]

theorem level_pow (n : ℕ) {j : ℤ} {v : Vec r} (hv : v ∈ D.level j) :
    (N^n).mulVec v ∈ D.level (j-2*n) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [show j-2*(↑(n+1):ℤ) = (j-2*n)-2 by omega,pow_succ',← mulVec_mulVec]
    exact D.lowers_level _ ih

theorem preserves_level (f : Vec r →ₗ[ℂ] Vec s) {c : ℂ} (hc : c ≠ 0)
    (he : ∀ v, f (N.mulVec v) = c • M.mulVec (f v)) (j : ℤ) : MapsTo f (D.level j) (E.level j) := by
  have hp (n : ℕ) (v : Vec r) : f ((N^n).mulVec v) = c^n • (M^n).mulVec (f v) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',← mulVec_mulVec,he,ih,mulVec_smul,smul_smul,← pow_succ',mulVec_mulVec,← pow_succ']
  have h₁ (i : Fin D.k) : f (D.v i) ∈ E.level (D.l i) := by
    apply E.level_of_killed
    have hh := hp (D.l i+1) (D.v i)
    rw [D.nil,map_zero] at hh
    exact (smul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ hc)
  intro v hv
  rw [← D.B.sum_repr v,map_sum]
  refine (E.level j).sum_mem fun i _ => ?_
  by_cases h : D.grade i ≤ j
  · rw [map_smul,D.basis_eq,hp]
    exact (E.level j).smul_mem _ ((E.level j).smul_mem _ (E.level_mono h (E.level_pow i.2.val (h₁ i.1))))
  rw [← Basis.coord_apply,(D.mem_level _ _).mp hv _ (lt_of_not_ge h),zero_smul,map_zero]
  exact (E.level j).zero_mem

theorem level_eq_of_smul {M : Mat r} (E : Chains M) {c : ℂ} (hc : c ≠ 0) (he : N = c • M) (j : ℤ) :
    D.level j = E.level j := by
  have h : M = c⁻¹ • N := by rw [he,inv_smul_smul₀ hc]
  exact le_antisymm (D.preserves_level E LinearMap.id hc (fun _ => by simp [he,smul_mulVec]) j)
    (E.preserves_level D LinearMap.id (inv_ne_zero hc) (fun _ => by simp [h,smul_mulVec]) j)

end ZilberPink.Coordinates.WeightEstimate.Chains
