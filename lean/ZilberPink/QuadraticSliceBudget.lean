import ZilberPink.QuadraticSliceTemplate
import ZilberPink.QuadraticSliceDyadic
import ZilberPink.ComparisonPullbackImage

/-!
# Quadratic slices with polynomial arithmetic budgets
-/

namespace ZilberPink.PathCover.QuadraticSlice

open Set Coordinates PolynomialOpen AffinePrincipal MvPolynomial Precision Function
noncomputable section
variable {d : ℕ} {p : Poly (d+1)}

theorem exists_bounded_slices (hp : p ≠ 0) (ha : PrimeChart.ArithmeticProjection.Algebraic p) :
    ∃ (q : AffinePrincipal.region p) (u : Vec (d+1)) (m e : ℕ), (∀ i, IsAlgebraic ℚ (q.val i)) ∧
      (∀ i, IsAlgebraic ℚ (u i)) ∧ ∀ (x : AffinePrincipal.region p) (k : ℕ),
      (model p).pointsOf (fun _ => into p x) 0 ∈ (model p).chartBounded k → ∃ n : ℕ,
        let a := (n:ℂ) • u
        let b := endTerm q a x
        (poles q a b).card ≤ m ∧
        (∀ z ∈ poles q a b, Locus.ArithmeticCost (fun _ : Fin 1 => z) ((2+k)^e) ((2+k)^e)) ∧
        ∀ t, Surjective (FundamentalGroup.map (regular q a b).onPoints t) := by
  obtain ⟨q,u,N,hq,hu,_,h⟩ := exists_slices hp
  obtain ⟨C,hC⟩ := cost_bound q u ha hq hu
  letI : IrreducibleSpace (part p) := (inferInstance : IrreducibleSpace (obj p hp).X)
  have hM : (model p).StableOverAlgebraics := stable p ha hp
  obtain ⟨D,hD⟩ := hM.point_cost_of_chartBounded
  let A := C*(4+2*N)
  refine ⟨q,u,(template q u).totalDegree,A+2*D,hq,hu,fun x k hk => ?_⟩
  let t := (2+k)^D
  have hx : Locus.ArithmeticCost x.val t t := by
    have hh := (hD k (into p x) hk 0 (nonzero p _)).restrict Fin.succ
    rw [chart_into] at hh
    exact hh
  obtain ⟨n,hn,he,ht⟩ := hx.exists_large_dilation N
  refine ⟨n,card_bound q u x n,fun z hz => ?_,h x n hn he⟩
  have hd : 1 ≤ t := one_le_pow₀ (by omega)
  have hsq : 1 ≤ t*t := by nlinarith only [hd]
  have hsize : 1+(t+(N+t*t)*2) ≤ (4+2*N)*(t*t) := by
    nlinarith only [hd,hsq,Nat.mul_le_mul_left N hsq]
  have hb : C*(1+(t+(N+t*t)*2)) ≤ (2+k)^(A+2*D) := calc
    _ ≤ C*((4+2*N)*(t*t)) := Nat.mul_le_mul_left _ hsize
    _ = A*(2+k)^(2*D) := by rw [two_mul D,pow_add,← mul_assoc]
    _ ≤ (2+k)^(A+2*D) := IntegralImages.mul_pow_le (by omega) _ _
  exact (hC x _ ht z hz).mono ((Nat.mul_le_mul_left C (by omega)).trans hb) hb

end
end ZilberPink.PathCover.QuadraticSlice
