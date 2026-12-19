import ZilberPink.LegendreAbsoluteProducts
import ZilberPink.ENAction

/-!
# Endomorphisms, tensor products and adjoint maps in the conjugate Hodge structures
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open PlaneGraph
namespace Absolute

def operator (x z : ℂ) := torusOperator 1 label (splitting (slope x)) z

variable (σ : ℂ ≃+* ℂ) {x y : ℂ} (hx : x ∉ twice) (hy : y ∉ twice) {T U : Mat 2}

include hx hy in
theorem intertwines (ht : Rational T) (h : Matches T (slope x) (slope y)) (z : ℂ) :
    twist σ x y T * operator (σ x) z = operator (σ y) z * twist σ x y T := by
  obtain ⟨hm,e,c,q,he,_⟩ := hom σ hx hy ht h
  rw [he] at hm ⊢
  by_cases hn : c = 0
  · simp [hn]
  have hu := (hm.unscaled hn).intertwines (positive (off σ hx)) (positive (off σ hy)) z
  rw [operator,operator,smul_mul_assoc,mul_smul_comm,hu]

include hx in
theorem hodge_endomorphism (ht : Rational T) (h : Matches T (slope x) (slope x)) :
    ∃ U : Mat 2, Rational U ∧ (∀ z, U * operator (σ x) z = operator (σ x) z * U) ∧
      deRhamMap (σ x) (σ x) U = σ.toRingHom.mapMatrix (deRhamMap x x T) :=
  ⟨twist σ x x T,(endomorphism σ hx ht h).1,intertwines σ hx hx ht h,comparison_twist σ hx hx T⟩

private theorem action_scaled {c : ℂ} (hc : c ≠ 0) (ht : T.det ≠ 0) :
    EndHodge.action (c • T) = EndHodge.action T := by
  have he : (c • T)⁻¹ = c⁻¹ • T⁻¹ := Matrix.inv_eq_right_inv (by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ hc,one_smul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht)])
  ext i j
  obtain ⟨a,b,rfl⟩ := EndHodge.exists_index i
  obtain ⟨u,v,rfl⟩ := EndHodge.exists_index j
  rw [EndHodge.action_index,EndHodge.action_index,he,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_mul_mul_comm,mul_inv_cancel₀ hc,one_mul]

include hx hy in
theorem adjoint (e : RationalChange 2) (h : Matches e.l (slope x) (slope y)) :
    ∃ f : RationalChange 2, Matches f.l (slope (σ x)) (slope (σ y)) ∧
      EndHodge.action (deRhamMap (σ x) (σ y) f.l) = σ.toRingHom.mapMatrix (EndHodge.action (deRhamMap x y e.l)) := by
  obtain ⟨hm,f,c,he⟩ := projective σ hx hy e h
  have hc : c ≠ 0 := by
    intro hn
    have ht := det_twist σ hx hy e.l
    rw [he,hn,zero_smul,show (0 : Mat 2).det = 0 by simp [Matrix.det_fin_two]] at ht
    exact (map_ne_zero σ).mpr e.det_left_ne_zero ht.symm
  rw [he] at hm
  refine ⟨f,hm.unscaled hc,?_⟩
  have hd : (deRhamMap x y e.l).det ≠ 0 := by
    rw [deRhamMap,Matrix.det_mul,Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (PlaneGraph.det_frame hy)) e.det_left_ne_zero) (PlaneGraph.det_frame hx)
  have hh := congrArg EndHodge.action (comparison_twist σ hx hy e.l)
  rw [he,RingHom.mapMatrix_apply,EndHodge.action_map_hom _ hd] at hh
  simpa only [deRhamMap,EndHodge.action_mul,action_scaled hc f.det_left_ne_zero,RingHom.mapMatrix_apply] using hh

include hx hy in
theorem tensor_product (ht : Rational T) (hu : Rational U)
    (h : Matches T (slope x) (slope y)) (k : Matches U (slope x) (slope y)) :
    ∃ V : Mat (2*2), (∀ i j, ∃ q : ℚ, (q:ℂ) = V i j) ∧
      (∀ z, V * EndHodge.pair (operator (σ x) z) (operator (σ x) z).transpose =
        EndHodge.pair (operator (σ y) z) (operator (σ y) z).transpose * V) ∧
      V = EndHodge.pair (twist σ x y T) (twist σ x y U).transpose := by
  refine ⟨_,?_,?_,rfl⟩
  · intro i j
    obtain ⟨a,b,rfl⟩ := EndHodge.exists_index (r := 2) i
    obtain ⟨c,d,rfl⟩ := EndHodge.exists_index (r := 2) j
    rw [EndHodge.pair_index]
    exact products σ hx hy ht hu h k a c b d
  intro z
  simp only [EndHodge.pair_mul,← Matrix.transpose_mul,intertwines σ hx hy ht h,intertwines σ hx hy hu k]

end Absolute
end
end ZilberPink.Legendre
