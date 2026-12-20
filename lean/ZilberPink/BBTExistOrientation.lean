import ZilberPink.BBTExistChange

/-!
# Rank two with positive period admits an integral elliptic orientation
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section
namespace UpperCharts

variable {a : Fin 2 → ℤ} {B : Mat 2} {Q : Matrix (Fin 2) (Fin 2) ℚ}

private theorem orient_pairing (h : Polarized 1 a Q B) :
    ∃ (e : RationalChange 2) (c : ℝ), e.integral ∧ 0 < c ∧
      ∀ u v, pairing Q u v = (c : ℂ) * pairing form (e.l.mulVec u) (e.l.mulVec v) := by
  have he (i j : Fin 2) : Q i j = -Q j i := by simpa using h.parity i j
  have hd (i : Fin 2) : Q i i = 0 := by linarith only [he i i]
  have hc : Q 1 0 ≠ 0 := by
    intro hc
    exact h.nondegenerate (by simp [Matrix.det_fin_two,hd,hc])
  let s : ℤ := if 0 < Q 1 0 then 1 else -1
  have hs : s*s=1 := by unfold s; split <;> norm_num
  have hp : 0 < (s : ℚ) * Q 1 0 := by
    unfold s
    split
    · simpa
    · simpa using (lt_of_le_of_ne (le_of_not_gt ‹¬ 0 < Q 1 0›) hc)
  let S : Matrix (Fin 2) (Fin 2) ℤ := !![s,0;0,1]
  have hS : S*S=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S,Matrix.mul_apply,Fin.sum_univ_two,hs]
  let T := (Int.castRingHom ℂ).mapMatrix S
  have hT : T*T=1 := by rw [show T = _ from rfl,← map_mul,hS,map_one]
  have hr (i j) : ∃ q : ℚ, (q : ℂ) = T i j := ⟨(S i j : ℚ),by simp [T]⟩
  let e : RationalChange 2 := ⟨T,T,hT,hT,hr,hr⟩
  have hi (i j) : ∃ q : ℤ, (q : ℂ) = T i j := ⟨S i j,rfl⟩
  refine ⟨e,(s : ℝ) * Q 1 0,⟨hi,hi⟩,by exact_mod_cast hp,fun u v => ?_⟩
  change _ = _ * pairing form (T.mulVec u) (T.mulVec v)
  rw [alternating]
  have hs' : (s : ℂ) * s = 1 := by exact_mod_cast hs
  simp [pairing,Fin.sum_univ_two,hd,he 0 1,T,S,Matrix.mulVec,dotProduct]
  linear_combination ((Q 1 0 : ℂ) * (u 0 * v 1 - u 1 * v 0)) * hs'

end UpperCharts

namespace Variation
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} (V : Variation M 2)

theorem exists_elliptic_change (hp : 0 < V.data.p (whole X)) (z : X) :
    ∃ S : ShiftedChange V.weight V.label (V.Q z) 1 UpperCharts.label UpperCharts.form, S.e.integral := by
  obtain ⟨m,hw,σ,ha⟩ := V.elliptic_shift hp
  have h := (V.tateShift m).polarized z z (V.covers z)
  rw [hw] at h
  obtain ⟨e,c,hi,hc,he⟩ := UpperCharts.orient_pairing h
  exact ⟨⟨e,σ,m,c,hc,hw,ha,he,⟨_,V.polarized z z (V.covers z)⟩,
    ⟨_,UpperCharts.polarized (τ := Complex.I) (by simp)⟩⟩,hi⟩

end Variation
end
end ZilberPink.Coordinates
