import ZilberPink.NodeHeckeRelation
import ZilberPink.CMAtInfinity
import Mathlib.LinearAlgebra.Lagrange

/-!
# A bivariate equation for each positive determinant

At integral nodes the Hecke product is a modular function with a
Laurent expansion. Subtracting powers of the modular invariant and
interpolating recovers one polynomial including all imprimitive sheets.
-/

namespace ZilberPink.Legendre.CM

open Delta Polynomial AtInfinity
noncomputable section

variable {N : ℕ}

private theorem at_node (hN : 0 < N) (i : ℕ) :
    ∃ p : Polynomial ℂ, ∀ z : ℂ, 0 < z.im → p.eval (J z + 768) = heckeProduct N (i-768) z := by
  let c : ℂ := i-768
  have hc : c ∈ O := O.sub_mem (O.natCast_mem i) (O.natCast_mem 768)
  have h (A : Rep N) := (Laurent.const hc).sub (Node.repSheet hN A).laurent_J hN
  obtain ⟨n,hn⟩ := (Node.Congruent.prod (fun A => Node.Congruent.refl (t:=1) (h A)) hN Finset.univ).left
  obtain ⟨p,_,hp⟩ := (generator hN).polynomial (modular_heckeProduct hN c) hn
  refine ⟨(p.map (algebraMap O ℂ)).comp (X-C 768),fun z hz => ?_⟩
  rw [eval_comp,eval_sub,eval_X,eval_C,add_sub_cancel_right,eval_map]
  exact hp z hz

theorem exists_heckePolynomial (hN : 0 < N) :
    ∃ P : Bivar, ∀ z : ℂ, 0 < z.im → ∀ y, value P y (J z+768) = heckeProduct N (y-768) z := by
  classical
  let D := Fintype.card (Rep N)
  let v := fun i : Fin (D+1) => (i.val : ℂ)
  have hv : Function.Injective v := fun _ _ h => Fin.ext (Nat.cast_injective h)
  choose r hr using fun i : Fin (D+1) => at_node hN i.val
  let s : Finset (Fin (D+1)) := Finset.univ
  let p := ∑ i ∈ s, C (r i) * (Lagrange.basis s v i).map C
  refine ⟨p,fun z hz y => ?_⟩
  let x := J z+768
  have hmap : (evalRingHom x).comp C = RingHom.id ℂ := RingHom.ext fun _ => eval_C
  have hp : p.map (evalRingHom x) = Lagrange.interpolate s v (fun i => (r i).eval x) := by
    unfold p
    rw [Polynomial.map_sum,Lagrange.interpolate_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map,hmap,Polynomial.map_id]
    rfl
  let g := Lagrange.nodal Finset.univ (fun A : Rep N => J (frac A.mat z)+768)
  have hg (t : ℂ) : g.eval t = heckeProduct N (t-768) z := by
    unfold g
    rw [Lagrange.eval_nodal,heckeProduct]
    exact Finset.prod_congr rfl fun _ _ => by ring
  have he : g = p.map (evalRingHom x) := by
    rw [hp]
    apply Lagrange.eq_interpolate_of_eval_eq _ hv.injOn
    · unfold g
      rw [Lagrange.degree_nodal,Finset.card_univ,show s.card = D+1 by simp [s]]
      exact_mod_cast Nat.lt_succ_self D
    intro i _
    rw [hg]
    exact (hr i z hz).symm
  change p.eval₂ (evalRingHom x) y = _
  rw [← eval_map,← he,hg]

theorem exists_correspondence_equation (hN : 0 < N) :
    ∃ P : Bivar, ∀ x y : ℂ, Correspondence N x y ↔ value P y x = 0 := by
  obtain ⟨P,hP⟩ := exists_heckePolynomial hN
  refine ⟨P,fun x y => ?_⟩
  constructor
  · rintro ⟨z,hz,rfl,A,hA,rfl⟩
    rw [hP z hz,add_sub_cancel_right]
    exact Node.product_vanishes hN hz A hA
  intro he
  obtain ⟨t,ht,ht',htx⟩ := exists_jInvariant x
  have hu := Patch.covers ht ht'
  let z := (Patch.pick t).value t
  have hz := (Patch.pick t).positive_value hu
  have hx : J z + 768 = x := (J_patch _ hu).trans htx
  rw [← hx,hP z hz,heckeProduct,Finset.prod_eq_zero_iff] at he
  obtain ⟨A,_,ha⟩ := he
  exact ⟨z,hz,hx,A.mat,A.det,by linear_combination -ha⟩

end
end ZilberPink.Legendre.CM
