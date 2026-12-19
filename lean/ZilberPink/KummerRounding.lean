import ZilberPink.LineApproxSize
import Mathlib.Algebra.Polynomial.OfFn

/-!
# Rounding in a basis of polynomial multiples

Shifts of two coprime polynomials span the space
in the specified degree range. Rounding the two
multipliers causes an error controlled in their
coordinates, regardless of the coefficients of
the original linear combination.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

abbrev realPoly (f : Polynomial ℤ) := f.map (Int.castRingHom ℝ)

theorem realPoly_map (f : Polynomial ℤ) : (realPoly f).map (algebraMap ℝ ℂ) = poly f := by
  rw [realPoly,Polynomial.map_map,Subsingleton.elim ((algebraMap ℝ ℂ).comp (Int.castRingHom ℝ)) (Int.castRingHom ℂ)]

theorem realPoly_degree (f : Polynomial ℤ) : (realPoly f).natDegree = f.natDegree :=
  natDegree_map_eq_of_injective (Int.castRingHom ℝ).injective_int _

private theorem exists_combination {m : ℕ} {f g p : Polynomial ℝ} (hc : IsCoprime f g)
    (hg : g.natDegree ≠ 0) (hm : f.natDegree + g.natDegree < m) (hp : p.natDegree < m) :
    ∃ u v : Polynomial ℝ, u.natDegree + f.natDegree < m ∧ v.natDegree + g.natDegree < m ∧ u*f + v*g = p := by
  obtain ⟨a,b,h⟩ := hc
  let u := p*a % g
  let v := p*b + (p*a/g)*f
  have hd : u.natDegree < g.natDegree := natDegree_mod_lt _ hg
  have he : u*f + v*g = p := by
    have hh := EuclideanDomain.mod_add_div (p*a) g
    unfold u v
    linear_combination f * hh + p * h
  refine ⟨u,v,by omega,?_,he⟩
  rcases eq_or_ne v 0 with hv|hv
  · rw [hv,natDegree_zero]; omega
  rw [← natDegree_mul hv (fun h => hg (by rw [h,natDegree_zero])),show v*g = p-u*f by rw [← he,add_sub_cancel_left]]
  exact (natDegree_sub_le _ _).trans_lt (max_lt hp (natDegree_mul_le.trans_lt (by omega)))

private theorem exists_rounded (u : Polynomial ℝ) : ∃ q : Polynomial ℤ,
    q.natDegree ≤ u.natDegree ∧ ∀ i, |(realPoly q - u).coeff i| ≤ 1 := by
  let q := ofFn (u.natDegree + 1) (fun i => ⌊u.coeff i⌋)
  have hd : q.natDegree ≤ u.natDegree := Nat.lt_succ_iff.mp (ofFn_natDegree_lt (by omega) _)
  refine ⟨q,hd,fun i => ?_⟩
  simp only [coeff_sub,realPoly,coeff_map]
  rcases le_or_gt i u.natDegree with hi|hi
  · have he : q.coeff i = ⌊u.coeff i⌋ := ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_of_le hi)
    rw [he]
    change |(⌊u.coeff i⌋:ℝ) - u.coeff i| ≤ 1
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (u.coeff i),Int.lt_floor_add_one (u.coeff i)]
  · simp [coeff_eq_zero_of_natDegree_lt hi,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)]

theorem exists_integral_combination {m : ℕ} {f g : Polynomial ℤ} {p : Polynomial ℝ}
    (hc : IsCoprime (realPoly f) (realPoly g)) (hg : g.natDegree ≠ 0) (hm : f.natDegree + g.natDegree < m)
    (hp : p.natDegree < m) : ∃ (q : Polynomial ℤ) (a b : Polynomial ℝ), q.natDegree < m ∧
      a.natDegree + f.natDegree < m ∧ b.natDegree + g.natDegree < m ∧
      (∀ i, |a.coeff i| ≤ 1) ∧ (∀ i, |b.coeff i| ≤ 1) ∧ realPoly q = p + a*realPoly f + b*realPoly g := by
  obtain ⟨u,v,hu,hv,he⟩ := exists_combination hc (by rwa [realPoly_degree])
    (by rwa [realPoly_degree,realPoly_degree]) hp
  rw [realPoly_degree] at hu hv
  obtain ⟨a,ha,ha'⟩ := exists_rounded u
  obtain ⟨b,hb,hb'⟩ := exists_rounded v
  refine ⟨a*f+b*g,realPoly a-u,realPoly b-v,?_,?_,?_,ha',hb',?_⟩
  · exact (natDegree_add_le _ _).trans_lt (max_lt (natDegree_mul_le.trans_lt (by omega))
      (natDegree_mul_le.trans_lt (by omega)))
  · have hh := natDegree_sub_le (realPoly a) u
    rw [realPoly_degree] at hh
    omega
  · have hh := natDegree_sub_le (realPoly b) v
    rw [realPoly_degree] at hh
    omega
  rw [realPoly,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,← he]
  unfold realPoly
  ring

end
end ZilberPink.Precision.LineApprox
