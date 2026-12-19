import ZilberPink.BoxHilbertRoots
import ZilberPink.BoxHilbertOrbit

/-!
# Bounded integral Hilbert points in one parameter
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

open CycloSpecialization Filter
variable {E : CoeffField} [NumberField E]

theorem exists_prime (b : ℕ) (s : Finset ℂ) :
    ∃ p : ℕ, b ≤ p ∧ Nat.Prime p ∧ ∃ ζ : ℂ, ζ ∉ s ∧ IsPrimitiveRoot ζ p := by
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (b + s.sup orderOf + 1)
  have h := Complex.isPrimitiveRoot_exp_of_coprime 1 p hp'.ne_zero (by simp)
  refine ⟨p,by omega,hp',_,fun hh => ?_,h⟩
  have hr := Finset.le_sup (f:=orderOf) hh
  rw [← h.eq_orderOf] at hr
  omega

theorem small_scalar (S : Finset (Polynomial (Polynomial E))) (hs : ∀ f ∈ S, Cover f) (W : Finset ℂ) :
    ∃ x ∉ W, Small x ∧ ∀ f ∈ S, Irreducible (specialize f x) := by
  classical
  let b := S.sup (fun f => (branchTest f).natDegree)
  obtain ⟨p,hp,hp',ξ,-,hξ⟩ := exists_prime (Module.finrank ℚ E * b + 2) ∅
  let Q := minpoly E ξ
  have hi : IsIntegral E ξ := (hξ.isIntegral hp'.pos).tower_top
  have hm : Q.Monic := minpoly.monic hi
  have hdeg : b < Q.natDegree := by
    by_contra! hn
    have := (degree_lower hp' hξ).trans (Nat.mul_le_mul_left _ hn)
    omega
  have hd : (1:Polynomial E).natDegree < Q.natDegree := by rw [natDegree_one]; omega
  obtain ⟨a,ha⟩ := eventually_atTop.mp (simultaneous hm hd one_ne_zero (minpoly.irreducible hi) S hs
    (fun f hf => (Finset.le_sup (f:=fun f => (branchTest f).natDegree) hf).trans_lt hdeg))
  let q := Q.map (algebraMap E ℂ)
  obtain ⟨m,hm',hm'',ζ,hw,hζ⟩ := exists_prime a (W.image q.eval)
  have hν := equation_degree hm hd ζ
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (equation Q 1 ζ)
    (degree_ne_of_natDegree_ne (hν.natDegree_eq.trans_ne ((Nat.zero_le b).trans_lt hdeg).ne'))
  have he : q.eval x = ζ := by
    simpa [q] using ((equation_root Q 1 x ζ).mp hx).symm
  have hdiv : Q ∣ X^p - 1 := minpoly.dvd E ξ (by simp [hξ.pow_eq_one])
  have hsmall : Small x := by
    apply small_of_eval (hm.map _) (by rw [hm.natDegree_map]; omega) hp'.pos _ hm''.pos hζ he
    simpa using (Polynomial.map_dvd (algebraMap E ℂ) hdiv)
  refine ⟨x,fun h => hw (Finset.mem_image.mpr ⟨x,h,he⟩),hsmall,fun f hf => ?_⟩
  obtain ⟨hs',ht⟩ := (ha m hm' hm'' ζ hζ).2 x hx f hf
  apply irreducible_of_orbit (specialize f x) ((hs f hf).monic.map _)
    ((hs f hf).pos.trans_eq ((hs f hf).monic.natDegree_map _).symm)
  · rwa [view_specialize]
  · rwa [view_specialize]

end
end ZilberPink.BoxHilbert
