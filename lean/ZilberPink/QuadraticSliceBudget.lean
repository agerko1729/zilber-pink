import ZilberPink.QuadraticSlicePoles
import ZilberPink.ComparisonCostFiber
import ZilberPink.DiskObstructionBox
import ZilberPink.CMHeightSlots
import ZilberPink.ComparisonPullbackCost
import ZilberPink.ComparisonPullbackImage

/-!
# Quadratic slices with polynomial arithmetic budgets
-/

/-!
## Uniform bounds on the number and arithmetic cost of deleted values

One polynomial in the parameter, the dilation and the prescribed
endpoint describes all the deleted values. Its specialization never
vanishes identically because the origin maps into the open set.
-/

namespace ZilberPink.PathCover.QuadraticSlice

open Set Coordinates PolynomialOpen AffinePrincipal MvPolynomial Precision
noncomputable section
variable {d : ℕ} {p : Poly d} (q : AffinePrincipal.region p) (a : Vec d)

def template : Poly ((d+1)+1) :=
  bind₁ (fun j => C (q.val j) + X 0 * (X (Fin.succ 0) * C (a j)) +
    X 0 ^ 2 * (X j.succ.succ - (C (q.val j) + X (Fin.succ 0) * C (a j)))) p

theorem eval_template (x : AffinePrincipal.region p) (c z : ℂ) :
    eval (Fin.cons z (Fin.cons c x.val)) (template q a) =
      eval (vector q (c • a) (endTerm q (c • a) x) z) p := by
  unfold template
  change aeval _ (bind₁ _ p) = aeval _ p
  rw [aeval_bind₁]
  congr 2
  ext j
  simp only [map_add,map_mul,map_sub,map_pow,aeval_C,aeval_X,Fin.cons_zero,Fin.cons_succ,vector,endTerm,
    Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Algebra.algebraMap_self_apply]

theorem pole_iff (x : AffinePrincipal.region p) (c z : ℂ) :
    z ∈ poles q (c • a) (endTerm q (c • a) x) ↔ eval (Fin.cons z (Fin.cons c x.val)) (template q a) = 0 := by
  rw [eval_template]
  exact not_iff_not.mp (valid _ _ _ _)

theorem card_bound (x : AffinePrincipal.region p) (c : ℂ) :
    (poles q (c • a) (endTerm q (c • a) x)).card ≤ (template q a).totalDegree := by
  let f := specializeHead (template q a) (Fin.cons c x.val)
  have he (z : ℂ) : f.eval z = eval (Fin.cons z (Fin.cons c x.val)) (template q a) := by
    unfold f
    rw [specializeHead,← eval_eq_eval_mv_eval']
  have hn : f ≠ 0 := by
    intro h
    apply zero_valid q (c • a) (endTerm q (c • a) x)
    rw [pole_iff,← he,h,Polynomial.eval_zero]
  have ht : poles q (c • a) (endTerm q (c • a) x) = f.roots.toFinset := by
    ext z
    rw [pole_iff,Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot,he]
  rw [ht]
  exact ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans
    (DiskObstruction.specialize_degree _ _)

theorem cost_bound (hp : PrimeChart.ArithmeticProjection.Algebraic p)
    (hq : ∀ i, IsAlgebraic ℚ (q.val i)) (ha : ∀ i, IsAlgebraic ℚ (a i)) :
    ∃ C : ℕ, ∀ (x : AffinePrincipal.region p) (c : ℂ) {m h : ℕ},
      Locus.ArithmeticCost (Fin.cons c x.val) m h →
      ∀ z ∈ poles q (c • a) (endTerm q (c • a) x),
        Locus.ArithmeticCost (fun _ : Fin 1 => z) (C*m) (C*(1+h)) := by
  obtain ⟨C,hC⟩ := algebraic_fiber_cost {template q a}
  refine ⟨C,fun x c {m h} hx z hz => ?_⟩
  have hb (i : Fin d) : IsAlgebraic ℚ ((c • a) i) := (hx.algebraic 0).mul (ha i)
  have hs (i : Fin d) : IsAlgebraic ℚ (endTerm q (c • a) x i) := (hx.algebraic i.succ).sub ((hq i).add (hb i))
  apply hC hx (algebraic_poles q _ _ ℚ hp hq hb hs z hz)
  · rintro _ rfl
    exact (pole_iff q a x c z).mp hz
  exact ⟨0,isAlgebraic_zero,template q a,mem_singleton _,fun he => zero_valid _ _ _ ((pole_iff _ _ _ _ _).mpr he)⟩

end
end ZilberPink.PathCover.QuadraticSlice

/-!
## Adjoining a large dyadic dilation at polynomial arithmetic cost
-/

namespace ZilberPink.Precision.Locus.ArithmeticCost

open Coordinates
noncomputable section
variable {n d h : ℕ} {x : Vec n}

theorem norm_dyadic (hx : ArithmeticCost x d h) : ‖x‖ ≤ (2:ℝ)^(h*d) := by
  obtain ⟨J,hJ,_,hm,hd,hh⟩ := hx
  letI := hJ
  let v := fun i => (⟨x i,hm i⟩ : J)
  rw [pow_mul]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  exact norm_le_of_logHeight (algebraMap J ℂ) hd (hh J le_rfl v rfl i)

theorem cons_dyadic (hx : ArithmeticCost x d h) (k : ℕ) :
    ArithmeticCost (Fin.cons ((2:ℂ)^k) x) d (h+k*2) := by
  obtain ⟨J,hJ,hg,hm,hd,hh⟩ := hx
  have hq : (2:ℂ)^k ∈ J := J.pow_mem (by exact J.natCast_mem 2) k
  refine ⟨J,hJ,hg,Fin.forall_fin_succ.mpr ⟨hq,hm⟩,hd,?_⟩
  intro E hE he v hv i
  letI := hE
  cases i using Fin.cases
  · have h₀ : v 0 = (2:E)^k := by
      apply (algebraMap E ℂ).injective
      rw [map_pow,map_ofNat]
      exact congrFun hv 0
    rw [h₀]
    exact ((HeightLE.natCast (K:=E) 2).pow k).mono (Nat.le_add_left ..)
  exact (hh E he (Fin.tail v) (funext fun i => congrFun hv i.succ) _).mono (Nat.le_add_right ..)

theorem exists_large_dilation (hx : ArithmeticCost x d h) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ‖x‖ ≤ n ∧ ArithmeticCost (Fin.cons (n:ℂ) x) d (h+(N+h*d)*2) := by
  let k := N+h*d
  refine ⟨2^k,(Nat.le_add_right N _).trans Nat.lt_two_pow_self.le,?_,?_⟩
  · rw [Nat.cast_pow,Nat.cast_ofNat]
    exact hx.norm_dyadic.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left ..))
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact hx.cons_dyadic _

end
end ZilberPink.Precision.Locus.ArithmeticCost

/-! ## Bounds for the quadratic slices -/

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
