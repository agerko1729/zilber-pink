import ZilberPink.NodeHeckeNormUnit
import ZilberPink.NodeHeckeCongruence
import ZilberPink.NodeHeckeRelation
import ZilberPink.CMGaloisReduction

/-!
# Preservation of the elliptic residue in characteristic seven

For algebraic-integer j-values linked by a positive-determinant
modular correspondence, either both or neither reduce to 1728,
with respect to any fixed reduction of the algebraic integers.
No coprimality condition on the determinant is imposed.
-/

/-!
## The Hecke polynomial at the elliptic value 1728 modulo seven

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

/-! ## Reduction in characteristic seven -/

namespace ZilberPink.Legendre.CM.Node

open Function Set Filter
open scoped Topology
noncomputable section

variable {N : ℕ} (hN : 0 < N) {a b : O}
include hN

theorem elliptic_divisibility (h : Correspondence N a b) :
    ∃ u v : O, (1728-a) ^ Fintype.card (Rep N) = (1728-b)*u + 7*v := by
  obtain ⟨c,hc,_,hj,he⟩ := hecke_integral hN
  obtain ⟨z,hz,hx,t,ht,hp⟩ := elliptic_product hN h a.property b.property
  have hi : Delta.J z ∈ O := by
    rw [show Delta.J z = (a:ℂ) - 768 by rw [← hx,add_sub_cancel_right]]
    exact O.sub_mem a.property (O.natCast_mem 768)
  let n := Fintype.card (Rep N)
  let q := (heckeProduct N 960 z - c * gap z ^ n)/7
  have hq : q ∈ O := he z hz hi
  refine ⟨⟨_,O.mul_mem ht hj⟩,⟨_,O.neg_mem (O.mul_mem hq hj)⟩,?_⟩
  apply Subtype.ext
  change (1728-(a:ℂ)) ^ n = (1728-(b:ℂ))*(t*c⁻¹) + 7*(-(q*c⁻¹))
  have hg : 1728-(a:ℂ) = gap z := by rw [← hx,gap]; ring
  rw [hg,← mul_assoc,← hp]
  unfold q
  field_simp
  ring

variable {K : Type} [CommRing K] [IsDomain K] [CharP K 7] (f : O →+* K)

theorem elliptic_reduction (h : Correspondence N a b) (he : f b = 1728) : f a = 1728 := by
  obtain ⟨u,v,hu⟩ := elliptic_divisibility hN h
  have hh := congrArg f hu
  have h₇ : (7 : K) = 0 := CharP.cast_eq_zero K 7
  simp only [map_pow,map_add,map_sub,map_mul,map_ofNat,he,h₇,sub_self,zero_mul,zero_add] at hh
  by_contra hn
  exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hn)) hh

theorem elliptic_reduction_iff (h : Correspondence N a b) : f a = 1728 ↔ f b = 1728 :=
  ⟨elliptic_reduction hN f (correspondence_symm hN h),elliptic_reduction hN f h⟩

end
end ZilberPink.Legendre.CM.Node
