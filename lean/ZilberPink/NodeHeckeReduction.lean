import ZilberPink.NodeHeckeSeven
import ZilberPink.NodeHeckeRelation
import ZilberPink.CMGaloisReduction

/-!
# Preservation of the elliptic residue in characteristic seven

For algebraic-integer j-values linked by a positive-determinant
modular correspondence, either both or neither reduce to 1728,
with respect to any fixed reduction of the algebraic integers.
No coprimality condition on the determinant is imposed.
-/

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
