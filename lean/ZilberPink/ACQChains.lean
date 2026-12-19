import ZilberPink.ACQLog
import ZilberPink.ACTJordan

/-!
# A rational basis of nilpotent strings
-/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix Module

variable {r : ℕ} {N : Mat r}

structure Chains (N : Mat r) where
  k : ℕ
  l : Fin k → ℕ
  v : Fin k → Vec r
  rat : ∀ i j, ∃ q : ℚ, (q:ℂ) = v i j
  nil : ∀ i, (N^(l i+1)).mulVec (v i) = 0
  B : Basis (Σ i, Fin (l i+1)) ℂ (Vec r)
  basis_eq : ∀ s, B s = (N^s.2.val).mulVec (v s.1)

theorem exists_chains (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N) (hn : IsNilpotent N) :
    Nonempty (Chains N) := by
  obtain ⟨k,l,v,hv,hN,hi,hs⟩ := exists_rational_chains_of_fixed hr hn
  exact ⟨⟨k,l,v,hv,hN,Basis.mk hi hs.ge,fun s => Basis.mk_apply _ _ _⟩⟩

namespace Chains

variable (D : Chains N)

abbrev Index := Σ i, Fin (D.l i+1)

def grade (s : D.Index) : ℤ := (D.l s.1:ℤ) - 2 * s.2.val

noncomputable def normSq (y : ℝ) (u : Vec r) : ℝ :=
  ∑ s, y ^ D.grade s * ‖D.B.coord s u‖^2

theorem real_v (i : Fin D.k) : star (D.v i) = D.v i := by
  funext j
  obtain ⟨q,hq⟩ := D.rat i j
  rw [Pi.star_apply,← hq,star_ratCast]

theorem real_basis (hr : N.map (starRingEnd ℂ) = N) (s : D.Index) : star (D.B s) = D.B s := by
  rw [D.basis_eq,star_action (real_pow hr _),D.real_v]

theorem real_coord (hr : N.map (starRingEnd ℂ) = N) (s : D.Index) (u : Vec r) :
    star (D.B.coord s u) = D.B.coord s (star u) := by
  classical
  conv_rhs => rw [← D.B.sum_repr u]
  simp only [star_sum,star_smul,D.real_basis hr,map_sum,map_smul,Basis.coord_apply,
    Basis.repr_self_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  simp

theorem shifted (i : Fin D.k) (j : Fin (D.l i+1)) (t : ℕ) :
    (N^t).mulVec (D.B ⟨i,j⟩) = if h : t + j.val ≤ D.l i then D.B ⟨i,⟨t+j.val,Nat.lt_succ_of_le h⟩⟩ else 0 := by
  rw [D.basis_eq,mulVec_mulVec,← pow_add]
  split
  · rw [D.basis_eq]
  rename_i h
  change (N^(t+j.val)).mulVec (D.v i) = 0
  obtain ⟨b,hb⟩ : ∃ b, t+j.val = b + (D.l i+1) := ⟨t+j.val-(D.l i+1),by omega⟩
  rw [hb,pow_add,← mulVec_mulVec,D.nil,mulVec_zero]

theorem dual_nil (i : Fin D.k) (u : Vec r) :
    D.B.coord ⟨i,Fin.last (D.l i)⟩ ((N^(D.l i+1)).mulVec u) = 0 := by
  classical
  have he : (D.B.coord ⟨i,Fin.last (D.l i)⟩).comp (N^(D.l i+1)).mulVecLin = 0 := by
    apply D.B.ext
    rintro ⟨j,t⟩
    change D.B.coord _ ((N^_).mulVec (D.B _)) = 0
    rw [D.shifted]
    split
    · rename_i h
      have hn : j ≠ i := by rintro rfl; omega
      simp [Basis.coord_apply,Ne.symm hn]
    exact map_zero _
  exact LinearMap.congr_fun he u

theorem dual_coord (i : Fin D.k) (j : Fin (D.l i+1)) (u : Vec r) :
    D.B.coord ⟨i,Fin.last (D.l i)⟩ ((N^(D.l i-j.val)).mulVec u) = D.B.coord ⟨i,j⟩ u := by
  classical
  have he : (D.B.coord ⟨i,Fin.last (D.l i)⟩).comp (N^(D.l i-j.val)).mulVecLin = D.B.coord ⟨i,j⟩ := by
    apply D.B.ext
    rintro ⟨i',j'⟩
    change D.B.coord _ ((N^_).mulVec (D.B _)) = _
    rw [D.shifted]
    by_cases hh : i' = i
    · subst i'
      split
      · simp only [Basis.coord_apply,Basis.repr_self_apply,Sigma.mk.inj_iff,true_and,heq_eq_eq,
          Fin.ext_iff,Fin.val_last]
        congr 1
        exact propext (by omega)
      rename_i h
      have hn : j' ≠ j := by rintro rfl; omega
      simp [Basis.coord_apply,Ne.symm hn]
    split <;> simp [Basis.coord_apply,Ne.symm hh]
  exact LinearMap.congr_fun he u

end Chains
end ZilberPink.Coordinates.WeightEstimate
