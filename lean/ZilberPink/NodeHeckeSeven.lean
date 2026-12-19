import ZilberPink.NodeHeckeNormUnit
import ZilberPink.NodeHeckeCongruence

/-!
# The Hecke polynomial at the elliptic value 1728 modulo seven

After division by the discriminant, the Eisenstein congruence
holds as an integral Laurent expansion on each sheet. The
discriminant norm then makes the product congruent to a unit
times a power of the original elliptic-value difference.
-/

namespace ZilberPink.Legendre.CM.Node

open Function Set Filter
open scoped Topology
noncomputable section

def gap (z : ℂ) := 960 - Delta.J z
def minusInv (z : ℂ) := -(disc z)⁻¹

theorem gap_eq {z : ℂ} (hz : 0 < z.im) : gap z = eisen z ^ 2 * minusInv z := by
  rw [minusInv,mul_neg,← div_eq_mul_inv,← ratio,ratio_eq hz,gap,neg_sub]

variable {N : ℕ} {F : ℂ → ℂ}

theorem Sheet.laurent_gap (S : Sheet N F) : Laurent N (gap ∘ F) :=
  (Laurent.const (O.natCast_mem 960)).sub S.laurent_J S.pos

theorem Sheet.laurent_minusInv (S : Sheet N F) : Laurent N (minusInv ∘ F) := by
  refine (((laurent_series S.series_inv).pow 2).mul S.laurent_gap).congr' ?_
  filter_upwards [cusp_pos,S.eisen_limit.eventually_ne one_ne_zero] with z hz he
  simp only [comp_apply,gap_eq (S.upper z hz),inv_pow,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ he),one_mul]

theorem Sheet.gap_congruent (S : Sheet N F) : Congruent N 7 (gap ∘ F) (minusInv ∘ F) := by
  have he : Congruent N 7 (fun z => eisen (F z)) (fun _ => 1) :=
    ⟨laurent_series S.series_eisen,Laurent.const O.one_mem,laurent_series S.series_correction⟩
  refine ((he.pow S.pos 2).mul (Congruent.refl S.laurent_minusInv) S.pos).congr' ?_ ?_
  · exact cusp_pos.mono fun z hz => (gap_eq (S.upper z hz)).symm
  · exact .of_forall fun z => by simp

theorem prod_minusInv {z c : ℂ} (hz : 0 < z.im) (h : discNorm N z = c) :
    ∏ A : Rep N, minusInv (frac A.mat z) = c⁻¹ * minusInv z ^ Fintype.card (Rep N) := by
  have he : discProd N z = c * disc z ^ Fintype.card (Rep N) :=
    (div_eq_iff (pow_ne_zero _ (disc_ne hz))).mp h
  simp only [minusInv,Finset.prod_neg,Finset.card_univ,Finset.prod_inv_distrib]
  rw [← discProd,he,mul_inv_rev,neg_pow ((disc z)⁻¹),inv_pow]
  ring

theorem hecke_congruent (hN : 0 < N) : ∃ c : ℂ, c ≠ 0 ∧ c ∈ O ∧ c⁻¹ ∈ O ∧
    Congruent N 7 (heckeProduct N 960) (fun z => c * gap z ^ Fintype.card (Rep N)) := by
  obtain ⟨a,ha,hi,hj,he⟩ := exists_norm_unit hN
  refine ⟨a⁻¹,inv_ne_zero ha,hj,by rwa [inv_inv],?_⟩
  have h := Congruent.prod (fun A => (repSheet hN A).gap_congruent) hN Finset.univ
  have hk : Congruent N 7 (heckeProduct N 960) (fun z => a⁻¹ * minusInv z ^ Fintype.card (Rep N)) :=
    h.congr' (.of_forall fun _ => rfl) (cusp_pos.mono fun z hz => prod_minusInv hz (he z hz))
  exact hk.trans ((Congruent.refl (Laurent.const hj)).mul ((idSheet hN).gap_congruent.symm.pow hN _) hN) hN

theorem hecke_integral (hN : 0 < N) : ∃ c : ℂ, c ≠ 0 ∧ c ∈ O ∧ c⁻¹ ∈ O ∧
    ∀ z : ℂ, 0 < z.im → Delta.J z ∈ O →
      (heckeProduct N 960 z - c * gap z ^ Fintype.card (Rep N))/7 ∈ O := by
  obtain ⟨c,hc,hi,hj,he⟩ := hecke_congruent hN
  have hm : Modular (fun z => c * gap z ^ Fintype.card (Rep N)) :=
    ⟨fun z hz => analyticAt_const.mul ((analyticAt_const.sub (Delta.modular_J.analytic z hz)).pow _),
      fun z hz => by simp only [gap,Delta.modular_J.inv z hz],
      fun z hz => by simp only [gap,Delta.modular_J.shift z hz]⟩
  exact ⟨c,hc,hi,hj,fun _ hz h => he.integral hN (modular_heckeProduct hN 960) hm hz h⟩

end
end ZilberPink.Legendre.CM.Node
