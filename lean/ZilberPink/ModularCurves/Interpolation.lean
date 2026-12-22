import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.ContentIdeal
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

/-!
# Plane intersections with an equation of smaller degree

The resultant restricts the first coordinate to a finite set.
Primitivity rules out a whole vertical line in any fiber, even
after extending the ground field.
-/

namespace ZilberPink.PlaneZeros

open Polynomial Set
noncomputable section

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {R Q : Polynomial (Polynomial k)}

def specialize (x : K) : Polynomial k →+* K :=
  (Polynomial.evalRingHom x).comp (mapRingHom (algebraMap k K))

def eval (R : Polynomial (Polynomial k)) (x y : K) : K :=
  (R.map (specialize x)).eval y

theorem specialize_ne_zero (h : R.IsPrimitive) (x : K) :
    R.map (specialize x) ≠ 0 := by
  intro he
  have hi := contentIdeal_map_eq_map_contentIdeal R (specialize x)
  rw [he,contentIdeal_zero,(isPrimitive_iff_contentIdeal_eq_top R).mp h,Ideal.map_top] at hi
  exact bot_ne_top hi

theorem resultant_nonzero (hr : Irreducible R) (hd : 0 < R.natDegree)
    (hq : Q ≠ 0) (h : Q.natDegree < R.natDegree) : R.resultant Q ≠ 0 := by
  let F := FractionRing (Polynomial k)
  let φ := algebraMap (Polynomial k) F
  have hi : Function.Injective φ := IsFractionRing.injective _ _
  have hp : Irreducible (R.map φ) :=
    (hr.isPrimitive hd.ne').irreducible_iff_irreducible_map_fraction_map.mp hr
  have hc : IsCoprime (R.map φ) (Q.map φ) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro he
    have hh := natDegree_le_of_dvd he ((Polynomial.map_ne_zero_iff hi).mpr hq)
    rw [natDegree_map_eq_of_injective hi, natDegree_map_eq_of_injective hi] at hh
    exact h.not_ge hh
  have hn := resultant_ne_zero _ _ hc
  rw [natDegree_map_eq_of_injective hi, natDegree_map_eq_of_injective hi, resultant_map_map] at hn
  exact fun he => hn (by rw [he,map_zero])

theorem finite (hr : Irreducible R) (hd : 0 < R.natDegree)
    (hq : Q ≠ 0) (h : Q.natDegree < R.natDegree) :
    {p : K × K | eval R p.1 p.2 = 0 ∧ eval Q p.1 p.2 = 0}.Finite := by
  have hn := resultant_nonzero hr hd hq h
  have hx := finite_setOf_isRoot ((Polynomial.map_ne_zero_iff (algebraMap k K).injective).mpr hn)
  have hy (x : K) := finite_setOf_isRoot (specialize_ne_zero (hr.isPrimitive hd.ne') x)
  obtain ⟨u,v,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant R Q le_rfl le_rfl (Or.inl hd.ne')
  apply (hx.biUnion (fun x _ => (hy x).image (Prod.mk x))).subset
  rintro ⟨x,y⟩ ⟨hr',hq'⟩
  refine mem_iUnion₂.mpr ⟨x,?_,y,hr',rfl⟩
  have hh := congrArg (fun P => eval P x y) he
  unfold eval at hr' hq' hh
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    eval_add,eval_mul,eval_C,hr',hq',zero_mul,add_zero] at hh
  exact hh.symm

end
end ZilberPink.PlaneZeros

/-!
# Interpolation on an asymmetric plane curve

Let R have degree b in Y, larger than its degree in X. On R = 0
we seek Y^k = P/Q with both polynomials of degree less than b
in Y and at most k-b in X. Counting coefficients in
P - Y^k Q = R T gives more unknowns than equations. The degree
bound in Y forces Q to be nonzero modulo R.
-/

namespace ZilberPink.IncidenceCount.Plane
open Polynomial Classical
noncomputable section
variable {K : Type*} [Field K]

private abbrev Rect (K : Type*) (b u : ℕ) := Fin b × Fin u → K

private def poly (b u : ℕ) : Rect K b u →ₗ[K] Polynomial (Polynomial K) where
  toFun v := ofFn b fun i => ofFn u fun j => v (i,j)
  map_add' v w := by
    rw [←map_add]
    congr 1
    funext i
    exact (ofFn (R:=K) u).map_add (fun j => v (i,j)) (fun j => w (i,j))
  map_smul' a v := by
    apply Polynomial.ext
    intro i
    simp only [coeff_smul,RingHom.id_apply]
    by_cases h : i < b
    · rw [ofFn_coeff_eq_val_of_lt _ h,ofFn_coeff_eq_val_of_lt _ h]
      rw [←map_smul]
      rfl
    simp only [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt h),smul_zero]

private def read (b u : ℕ) : Polynomial (Polynomial K) →ₗ[K] Rect K b u where
  toFun P ij := (P.coeff ij.1).coeff ij.2
  map_add' _ _ := by ext; simp [coeff_add]
  map_smul' _ _ := by ext; simp [coeff_smul]

private theorem read_poly {b u : ℕ} (v : Rect K b u) :
    read b u (poly b u v) = v := by
  funext ⟨i,j⟩
  change ((ofFn (R:=Polynomial K) b _).coeff i.val).coeff j.val = _
  rw [ofFn_coeff_eq_val_of_lt _ i.isLt,ofFn_coeff_eq_val_of_lt _ j.isLt]

private theorem poly_degree {b u : ℕ} (hb : 0 < b) (v : Rect K b u) :
    (poly b u v).natDegree < b := ofFn_natDegree_lt hb _

private theorem inner_degree {b u : ℕ} (hu : 0 < u) (v : Rect K b u) (i : ℕ) :
    ((poly b u v).coeff i).natDegree < u := by
  change ((ofFn (R:=Polynomial K) b _).coeff i).natDegree < u
  by_cases h : i < b
  · rw [ofFn_coeff_eq_val_of_lt _ h]
    exact ofFn_natDegree_lt hu _
  rwa [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt h),natDegree_zero]

private theorem read_zero {P : Polynomial (Polynomial K)} {b u : ℕ}
    (hb : P.natDegree < b) (hu : ∀ i, (P.coeff i).natDegree < u)
    (h : read b u P = 0) : P = 0 := by
  apply Polynomial.ext
  intro i
  rw [coeff_zero]
  by_cases hi : i < b
  · apply Polynomial.ext
    intro j
    rw [coeff_zero]
    by_cases hj : j < u
    · exact congrFun h (⟨i,hi⟩,⟨j,hj⟩)
    exact coeff_eq_zero_of_natDegree_lt ((hu i).trans_le (le_of_not_gt hj))
  exact coeff_eq_zero_of_natDegree_lt (hb.trans_le (le_of_not_gt hi))

private def remainder (R : Polynomial (Polynomial K)) (b u k v : ℕ) :
    (Rect K b u × Rect K b u × Rect K k v) →ₗ[K] Polynomial (Polynomial K) where
  toFun z := poly b u z.1 - X^k * poly b u z.2.1 - R * poly k v z.2.2
  map_add' _ _ := by simp [map_add,mul_add]; abel
  map_smul' _ _ := by simp [map_smul,smul_sub]

private theorem remainder_degree (R : Polynomial (Polynomial K)) {a b u k v : ℕ}
    (hb : 0 < b) (hk : 0 < k) (hv : 0 < v) (he : u = a+v)
    (hR : R.natDegree = b) (hi : ∀ i, (R.coeff i).natDegree ≤ a)
    (z : Rect K b u × Rect K b u × Rect K k v) :
    let U := remainder R b u k v z
    U.natDegree < b+k ∧ ∀ i, (U.coeff i).natDegree < u := by
  have hu : 0 < u := by omega
  let P := poly b u z.1
  let Q := poly b u z.2.1
  let T := poly k v z.2.2
  change (P-X^k*Q-R*T).natDegree < b+k ∧ ∀ i, ((P-X^k*Q-R*T).coeff i).natDegree < u
  have hP : P.natDegree < b := poly_degree hb _
  have hQ : Q.natDegree < b := poly_degree hb _
  have hT : T.natDegree < k := poly_degree hk _
  constructor
  · refine (natDegree_sub_le ..).trans_lt (max_lt ?_ ?_)
    · refine (natDegree_sub_le ..).trans_lt (max_lt (by omega) (natDegree_mul_le.trans_lt ?_))
      rw [natDegree_X_pow]
      omega
    exact natDegree_mul_le.trans_lt (by omega)
  intro i
  rw [coeff_sub,coeff_sub]
  refine (natDegree_sub_le ..).trans_lt (max_lt ?_ ?_)
  · refine (natDegree_sub_le ..).trans_lt (max_lt (inner_degree hu _ _) ?_)
    rw [coeff_X_pow_mul']
    split_ifs
    · exact inner_degree hu _ _
    simpa only [natDegree_zero] using hu
  rw [coeff_mul]
  apply lt_of_le_of_lt (b:=u-1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro ij _
  have h₁ := hi ij.1
  have h₂ : (T.coeff ij.2).natDegree < v := inner_degree hv _ _
  exact natDegree_mul_le.trans (by omega)

/-- Low-degree representation of a power of the outer variable modulo R. -/
theorem interpolate (R : Polynomial (Polynomial K)) (a : ℕ)
    (hd : R.natDegree = a+1) (hi : ∀ i, (R.coeff i).natDegree ≤ a) :
    ∃ (m : ℕ) (P Q T : Polynomial (Polynomial K)),
      P.natDegree ≤ a ∧ Q.natDegree ≤ a ∧
      (∀ i, (P.coeff i).natDegree ≤ m) ∧ (∀ i, (Q.coeff i).natDegree ≤ m) ∧
      Q ≠ 0 ∧ P-X^(m+a+1)*Q = R*T := by
  let b := a+1
  let v := a^2+1
  let m := a+a^2
  let u := m+1
  let k := m+a+1
  have hb : 0 < b := Nat.zero_lt_succ _
  have hv : 0 < v := Nat.zero_lt_succ _
  have hu : 0 < u := Nat.zero_lt_succ _
  have hk : 0 < k := Nat.zero_lt_succ _
  have he : u = a+v := by unfold u m v;omega
  let F := remainder R b u k v
  let G := (read (K:=K) (b+k) u).comp F
  have hn : ¬Function.Injective G := by
    intro h
    have hh := LinearMap.finrank_le_finrank_of_injective h
    simp only [Rect,Module.finrank_prod,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin] at hh
    have hh' : b*u+(b*u+k*v) = (b+k)*u+(a+1) := by
      unfold b v k u m
      ring
    omega
  obtain ⟨z,w,hzw,hne⟩ := Function.not_injective_iff.mp hn
  let t := z-w
  have h0 : G t = 0 := by simp only [t,map_sub,hzw,sub_self]
  obtain ⟨hout,hin⟩ := remainder_degree R hb hk hv he hd hi t
  have h' := read_zero hout hin h0
  let P := poly b u t.1
  let Q := poly b u t.2.1
  let T := poly k v t.2.2
  have hr : P-X^k*Q = R*T := sub_eq_zero.mp h'
  have hP : P.natDegree ≤ a := Nat.lt_succ_iff.mp (poly_degree hb t.1)
  refine ⟨m,P,Q,T,hP,Nat.lt_succ_iff.mp (poly_degree hb t.2.1),
    fun i => Nat.lt_succ_iff.mp (inner_degree hu t.1 i),
    fun i => Nat.lt_succ_iff.mp (inner_degree hu t.2.1 i),?_,hr⟩
  intro hQ
  rw [hQ,mul_zero,sub_zero] at hr
  have hR : R ≠ 0 := by rintro rfl;simp at hd
  have hT : T = 0 := by
    by_contra ht
    rw [hr,natDegree_mul hR ht,hd] at hP
    omega
  have hp : P = 0 := by rw [hr,hT,mul_zero]
  have ht₁ : t.1 = 0 := (read_poly _).symm.trans ((congrArg (read b u) hp).trans (map_zero _))
  have ht₂ : t.2.1 = 0 := (read_poly _).symm.trans ((congrArg (read b u) hQ).trans (map_zero _))
  have ht₃ : t.2.2 = 0 := (read_poly _).symm.trans ((congrArg (read k v) hT).trans (map_zero _))
  exact hne (sub_eq_zero.mp (show t = 0 from Prod.ext ht₁ (Prod.ext ht₂ ht₃)))

end
end ZilberPink.IncidenceCount.Plane
