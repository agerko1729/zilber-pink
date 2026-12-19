import ZilberPink.FaceGrowthFunctor
import ZilberPink.ACQDual

/-!
# Detecting a weight level by the polarization

We reuse the dual string argument and the representation and
pairing identities from `ACQDual` and `ACBMetric`.
-/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix NormedSpace PuncturedLine

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {H : ℂ → Mat r} {N B : Mat r}

theorem represents_real (hq : Q.det ≠ 0) (f : Vec r →ₗ[ℂ] ℂ)
    (hf : ∀ i, star (f (Pi.single i 1)) = f (Pi.single i 1)) :
    ∃ v : Vec r, star v = v ∧ ∀ u, pairing Q u v = f u := by
  let v := ∑ i, f (Pi.single i 1) • dualVector Q i
  refine ⟨v,by simp only [v,star_sum,star_smul,hf,star_dualVector],fun u => ?_⟩
  have hu := congrArg f ((Pi.basisFun ℂ (Fin r)).sum_repr u)
  simp only [map_sum,map_smul,Pi.basisFun_repr,Pi.basisFun_apply,smul_eq_mul] at hu
  rw [← hu,pairing_eq_dotProduct,show v = _ from rfl,mulVec_sum,dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mulVec_smul,dotProduct_smul,← pairing_eq_dotProduct,pairing_dualVector hq,smul_eq_mul,mul_comm]

theorem zero_of_orthogonal (hq : Q.det ≠ 0) {v : Vec r} (h : ∀ u, pairing Q u v = 0) :
    v = 0 := by
  have he : (Q.map (algebraMap ℚ ℂ)).mulVec v = 0 := by
    funext i
    simpa only [pairing_eq_dotProduct,single_one_dotProduct,Pi.zero_apply] using h (Pi.single i 1)
  have hi : IsUnit (Q.map (algebraMap ℚ ℂ)) :=
    ((isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr hq)).map (algebraMap ℚ ℂ).mapMatrix
  exact mulVec_injective_of_isUnit hi (he.trans (mulVec_zero _).symm)

private theorem pairing_swap (hB : Polarized w a Q B) (v u : Vec r) :
    pairing Q v u = (-1 : ℂ) ^ w * pairing Q u v := by
  unfold pairing
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hB.parity j i]
  push_cast
  ac_rfl

theorem Shift.level_of_pairing (h : Shift w a Q H (exp N)) (hn : IsNilpotent N)
    (hr : N.map (starRingEnd ℂ) = N) (D : Chains N) (j : ℤ) (v : Vec r)
    (hv : ∀ u ∈ D.level (-j-1), pairing Q u v = 0) : v ∈ D.level j := by
  have hp := (h.horizontal Complex.I (by simp)).1
  refine (D.mem_level _ _).mpr fun s hs => ?_
  rcases s with ⟨i,k⟩
  let t : D.Index := ⟨i,Fin.last (D.l i)⟩
  obtain ⟨x,_,hx⟩ := represents_real hp.nondegenerate (D.B.coord t)
    (fun m => by rw [D.real_coord hr,Pi.star_single,star_one])
  have he : (N^(D.l i+1)).mulVec x = 0 := by
    apply zero_of_orthogonal hp.nondegenerate
    intro u
    have hh := h.adjoint_pow hn (D.l i+1) u x
    rw [hx,D.dual_nil] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ (by norm_num))
  have hd : (N^(D.l i-k.val)).mulVec x ∈ D.level (-j-1) := by
    have ha := D.level_pow (D.l i-k.val) (D.level_of_killed he)
    change j < (D.l i:ℤ)-2*k.val at hs
    exact D.level_mono (by have := k.isLt;omega) ha
  rw [← D.dual_coord,← hx,h.adjoint_pow hn,pairing_swap hp,hv _ hd,mul_zero,mul_zero]

end ZilberPink.Coordinates.WeightEstimate
