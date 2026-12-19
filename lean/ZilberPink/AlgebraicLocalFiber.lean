import ZilberPink.AlgebraicLocalSeparated

/-!
# Parameters of an injective finite projection generate the local ideal

A polynomial which is nonzero at the center and zero at the other
root tuples stays separating after multiplication by a function
taking the value one at the center.
-/

namespace ZilberPink.PrimeChart

open Coordinates MvPolynomial
noncomputable section

variable {n : ℕ}

open Set Filter
open scoped Topology
variable (P : Spec n) (d : ℕ) [Algebra (Pol d) (Coord P)]
    [IsScalarTower ℂ (Pol d) (Coord P)] [FaithfulSMul (Pol d) (Coord P)]
    [Algebra.IsIntegral (Pol d) (Coord P)]

omit [IsScalarTower ℂ (Pol d) (Coord P)] [FaithfulSMul (Pol d) (Coord P)] in
private theorem separator (x : Vec n) :
    ∃ p : Pol n, eval x p ≠ 0 ∧ ∀ v : Pol n, eval x v = 1 → Separates P d x (p*v) := by
  classical
  let f := fun i => minpoly (Pol d) (coords P i)
  let t := readTuple P (normCoords P d) x
  have hm (i) : (f i).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  let S := fun i => ((f i).map (eval t)).roots.toFinset.erase (x i)
  let p : Pol n := ∏ i, ∏ z ∈ S i, (X i - C z)
  have he (y : Vec n) : eval y p = ∏ i, ∏ z ∈ S i, (y i - z) := by
    simp only [p,map_prod,map_sub,eval_X,eval_C]
  have hx : eval x p ≠ 0 := by
    rw [he]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun z hz =>
      sub_ne_zero.mpr (Finset.mem_erase.mp hz).1.symm
  refine ⟨p,hx,fun v hv y hy h => funext fun i => ?_⟩
  by_contra hn
  have hr : ((f i).map (eval t)).IsRoot (y i) := by
    rw [Polynomial.IsRoot,← Polynomial.eval₂_eq_eval_map]
    exact hy i
  have hz : y i ∈ S i := Finset.mem_erase.mpr
    ⟨hn,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ((hm i).map _).ne_zero).mpr hr)⟩
  have hzero : eval y p = 0 := by
    rw [he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero hz (sub_self _))
  rw [map_mul,map_mul,hzero,zero_mul,hv,mul_one] at h
  exact hx h.symm

def centeredNorm (x : Vec n) (i : Fin d) : Coord P :=
  normCoords P d i - algebraMap ℂ (Coord P) (readTuple P (normCoords P d) x i)

omit [FaithfulSMul (Pol d) (Coord P)] [Algebra.IsIntegral (Pol d) (Coord P)] in
private theorem base_mem {x : Vec n} {p : Pol d} (hp : eval (readTuple P (normCoords P d) x) p = 0) :
    algebraMap (Pol d) (Coord P) p ∈ Ideal.span (range (centeredNorm P d x)) := by
  let J := Ideal.span (range (centeredNorm P d x))
  let f := Ideal.Quotient.mkₐ ℂ J
  let t := readTuple P (normCoords P d) x
  have he : f.comp (IsScalarTower.toAlgHom ℂ (Pol d) (Coord P)) =
      (Algebra.ofId ℂ _).comp (aeval t) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,aeval_X]
    change f (normCoords P d i) = algebraMap ℂ _ (t i)
    rw [← f.commutes]
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (Ideal.subset_span (mem_range_self i))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change (f.comp (IsScalarTower.toAlgHom ℂ (Pol d) (Coord P))) p = 0
  rw [he,AlgHom.comp_apply,show aeval t p = 0 from hp,map_zero]

theorem generators_of_finite_projection {x : Vec n} (hx : x ∈ locus P) {U : Set (Vec n)} (hU : U ∈ 𝓝 x)
    (hi : InjOn (readTuple P (normCoords P d)) (locus P ∩ U)) :
    LocalGenerators P hx (centeredNorm P d x) := by
  let t := readTuple P (normCoords P d) x
  let c := character P hx
  let a := algebraMap ℂ (Coord P)
  let J := Ideal.span (range (centeredNorm P d x))
  let I := pointIdeal P hx
  let f := algebraMap (Coord P) (Local P hx)
  let K := (J.map f).comap f
  have hK (v : Coord P) : v ∈ K ↔ ∃ s ∉ I, s*v ∈ J :=
    IsLocalization.algebraMap_mem_map_algebraMap_iff I.primeCompl (Local P hx) J v
  have hbase := above_character P d hx
  have hm (p : Pol n) (hp : Separates P d x p) :
      coordMap P p - a (eval x p) ∈ K := by
    let b := coordMap P p
    let z := eval x p
    let F := minpoly (Pol d) b
    obtain ⟨q,hq,he⟩ := simple_at_of_separates P d hx hU hi hp
    have hc : c (a z) = c b := (c.commutes z).trans (character_coordMap P hx p).symm
    have hs : q.eval (a z) ∉ I := by
      change c.toRingHom (q.eval (a z)) ≠ 0
      rw [← Polynomial.eval₂_at_apply,show c.toRingHom (a z) = c.toRingHom b from hc,
        Polynomial.eval₂_at_apply]
      exact hq
    have hz : eval t (F.eval (C z)) = 0 := by
      rw [← Polynomial.eval₂_at_apply,eval_C,show z = c b from (character_coordMap P hx p).symm]
      exact hbase.root b
    have hb := base_mem P d hz
    have hh : algebraMap (Pol d) (Coord P) (C z) = a z :=
      (IsScalarTower.algebraMap_apply ℂ (Pol d) (Coord P) z).symm
    rw [← Polynomial.eval₂_at_apply,hh,Polynomial.eval₂_eq_eval_map,he,
      Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hb
    refine (hK _).mpr ⟨_,hs,?_⟩
    rw [mul_comm,← neg_sub,neg_mul]
    exact J.neg_mem hb
  refine ⟨fun i => ?_,fun v hv => ?_⟩
  · change c (centeredNorm P d x i) = 0
    simp [centeredNorm,readTuple,readCoord_eq P hx,c]
  obtain ⟨p,hp,hsep⟩ := separator P d x
  let w := 1 + liftCoord P v
  have hw : eval x w = 1 := by
    rw [show w = _ from rfl,map_add,map_one,← character_coordMap P hx,coordMap_liftCoord]
    exact add_eq_left.mpr hv
  have h₁ := hm (p * 1) (hsep 1 (map_one _))
  have h₂ := hm (p * w) (hsep w hw)
  have he : coordMap P (p * w) - a (eval x (p * w)) -
      (coordMap P (p * 1) - a (eval x (p * 1))) = coordMap P p * v := by
    rw [map_mul,map_mul,hw,mul_one,mul_one]
    simp only [w,map_add,map_one,coordMap_liftCoord]
    ring
  have hu : IsUnit (f (coordMap P p)) := IsLocalization.map_units (M := I.primeCompl) (Local P hx)
    ⟨coordMap P p,show character P hx (coordMap P p) ≠ 0 by rwa [character_coordMap]⟩
  have hmul := he ▸ K.sub_mem h₂ h₁
  change f (coordMap P p * v) ∈ J.map f at hmul
  rw [map_mul,(J.map f).unit_mul_mem_iff_mem hu] at hmul
  exact (hK v).mp hmul

end
end ZilberPink.PrimeChart
