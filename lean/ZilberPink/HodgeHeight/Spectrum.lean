import ZilberPink.HodgeHeight.Grading
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import ZilberPink.IntegerKernel
import ZilberPink.IntegralEigenvalue

/-! # Marked Hodge tensors from integral grading directions -/

/-!
## Evaluating a restricted characteristic polynomial at the ambient matrix

Work in the saturated lattice of the invariant subspace to prove
integrality. To control the entries of the evaluated polynomial,
bound its roots using their eigenvectors in the ambient space.
No size bound on the lattice basis is needed.
-/

namespace ZilberPink.Coordinates.QuadraticLie
open Matrix Module Set
noncomputable section
variable {J : Type} [Fintype J]
local notation "ℤℂ" => Int.castRingHom ℂ

open private embedding from ZilberPink.HodgeHeight.Grading

private theorem integral_restriction (X : Matrix J J ℤ) (U : Submodule ℂ (J → ℂ))
    (hU : ∀ σ : ℂ ≃+* ℂ, ∀ x ∈ U, σ ∘ x ∈ U)
    (h : ∀ x ∈ U, (X.map ℤℂ).mulVecLin x ∈ U) :
    ∃ p : Polynomial ℤ, p.map ℤℂ = ((X.map ℤℂ).mulVecLin.restrict h).charpoly := by
  obtain ⟨s, A, L, hL, hA⟩ := embedding U hU
  let T := (A.map ℤℂ).mulVecLin
  let R := (L.map ℤℂ).mulVecLin
  have he (x) : R (T x) = x := by
    change (L.map ℤℂ).mulVec ((A.map ℤℂ).mulVec x) = x
    rw [mulVec_mulVec, ← Matrix.map_mul, hL]
    simp
  let E : (Fin s → ℂ) ≃ₗ[ℂ] U :=
    { toLinearMap := T.codRestrict U (fun x => hA ▸ (show T x ∈ T.range from ⟨x, rfl⟩))
      invFun := fun x => R x.val
      left_inv := he
      right_inv := fun x => Subtype.ext (by
        obtain ⟨y, hy⟩ : x.val ∈ T.range := hA.ge x.property
        change T (R x.val) = x.val
        rw [←hy, he]) }
  let M := L * X * A
  have hm : E.symm.conj ((X.map ℤℂ).mulVecLin.restrict h) = (M.map ℤℂ).mulVecLin := by
    apply LinearMap.ext
    intro x
    change (L.map ℤℂ).mulVec ((X.map ℤℂ).mulVec ((A.map ℤℂ).mulVec x)) = ((L * X * A).map ℤℂ).mulVec x
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.map_mul, Matrix.map_mul]
  refine ⟨M.charpoly, ?_⟩
  rw [← E.symm.charpoly_conj, hm, Matrix.charpoly_mulVecLin, Matrix.charpoly_map]

variable [DecidableEq J]

private theorem product_bound (A : Matrix J J ℂ) (H : ℝ) (hn : 0 ≤ H)
    (hb : ∀ i j, ‖A i j‖ ≤ H) (s : Multiset ℂ)
    (hs : ∀ c ∈ s, ‖c‖ ≤ Fintype.card J * H) :
    ∀ i j, ‖(Polynomial.aeval A (s.map (fun c => Polynomial.X - Polynomial.C c)).prod) i j‖ ≤
      (1+2*Fintype.card J*H)^s.card := by
  let B := 1+2*(Fintype.card J:ℝ)*H
  have hB : 0 ≤ B := by unfold B; positivity
  induction s using Multiset.induction_on with
  | empty =>
    intro i j
    by_cases h : i = j <;> simp [h]
  | @cons c s ih =>
    have hc := hs c (Multiset.mem_cons_self ..)
    let M := Polynomial.aeval A (s.map (fun x => Polynomial.X - Polynomial.C x)).prod
    have hM : ∀ i j, ‖M i j‖ ≤ B^s.card := ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
    intro i j
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      sub_mul, ←Algebra.smul_def, Multiset.card_cons, pow_succ]
    change ‖(A*M) i j - c*M i j‖ ≤ B^s.card * B
    have hh : ‖(A*M) i j‖ ≤ Fintype.card J * (H * B^s.card) := by
      rw [mul_apply]
      refine (norm_sum_le ..).trans ?_
      calc
        _ ≤ ∑ _ : J, H * B^s.card := Finset.sum_le_sum fun l _ => by
          rw [norm_mul]
          exact mul_le_mul (hb _ _) (hM _ _) (norm_nonneg _) hn
        _ = _ := by simp
    have he : ‖c * M i j‖ ≤ Fintype.card J * H * B^s.card := by
      rw [norm_mul]
      exact mul_le_mul hc (hM i j) (norm_nonneg _) (by positivity)
    refine (norm_sub_le _ _).trans ((add_le_add hh he).trans ?_)
    rw [show B^s.card*B = B^s.card + 2*(Fintype.card J:ℝ)*H*B^s.card by unfold B; ring]
    linarith only [pow_nonneg hB s.card]

/-- The bound is independent of the invariant subspace and of the
height of any basis for it. -/
theorem restricted_bound (J : Type) [Fintype J] [DecidableEq J] :
    ∃ C e : ℕ, ∀ (X : Matrix J J ℤ) (U : Submodule ℂ (J → ℂ)),
      (∀ σ : ℂ ≃+* ℂ, ∀ x ∈ U, σ ∘ x ∈ U) →
      ∀ (h : ∀ x ∈ U, (X.map ℤℂ).mulVecLin x ∈ U) (H : ℕ), (∀ i j, ‖(X i j : ℂ)‖ ≤ H) →
      ∃ Y : Matrix J J ℤ,
        Y.map ℤℂ = Polynomial.aeval (X.map ℤℂ) ((X.map ℤℂ).mulVecLin.restrict h).charpoly ∧
        ∀ i j, ‖(Y i j : ℂ)‖ ≤ (C*(1+H)^e : ℕ) := by
  let n := Fintype.card J
  refine ⟨(1+2*n)^n, n, fun X U hU h H hH => ?_⟩
  let A := X.map ℤℂ
  let f : U →ₗ[ℂ] U := A.mulVecLin.restrict h
  obtain ⟨p, hp⟩ := integral_restriction X U hU h
  let Y := Polynomial.aeval X p
  have he : Y.map ℤℂ = Polynomial.aeval A f.charpoly := by
    rw [←hp]
    exact Polynomial.map_aeval_eq_aeval_map (φ := ℤℂ) (ψ := (ℤℂ).mapMatrix) (Subsingleton.elim _ _) p X
  have hs := IsAlgClosed.splits f.charpoly
  have hc : f.charpoly.roots.card ≤ n := by
    rw [←hs.natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
    simpa only [Module.finrank_pi] using U.finrank_le
  have hr (c) (hc : c ∈ f.charpoly.roots) : ‖c‖ ≤ n*(H:ℝ) := by
    have hl : Module.End.HasEigenvalue f c := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
      exact Polynomial.isRoot_of_mem_roots hc
    obtain ⟨v, hv⟩ := hl.exists_hasEigenvector
    exact norm_eigenvalue_le (M := A) hH (fun he => hv.2 (Subtype.ext he))
      (congrArg Subtype.val hv.apply_eq_smul)
  refine ⟨Y, he, fun i j => ?_⟩
  change ‖(Y.map ℤℂ) i j‖ ≤ _
  rw [he, hs.eq_prod_roots_of_monic f.charpoly_monic]
  have hh : 1 ≤ 1+2*(n:ℝ)*H := le_add_of_nonneg_right (by positivity)
  refine ((product_bound A H (Nat.cast_nonneg _) hH _ hr i j).trans (pow_le_pow_right₀ hh hc)).trans ?_
  push_cast
  rw [←mul_pow]
  apply pow_le_pow_left₀ (zero_le_one.trans hh)
  linarith

end
end ZilberPink.Coordinates.QuadraticLie

/-!
## Interpolating restricted Cayley–Hamilton equations

A single finite grid works for all matrix entries and all test vectors
in fixed dimensions. Polynomial coefficients can therefore be functions
of these data. No height bound for a basis of the invariant space is needed.
-/

namespace ZilberPink.Coordinates.QuadraticLie

open Set Matrix
noncomputable section

variable {J : Type} [Fintype J] [DecidableEq J] {t s : ℕ}
private abbrev Sq (J R : Type) := Matrix J J R

private def combo {R : Type} [CommRing R] (u : Fin t → R) (A : Fin t → Sq J R) : Sq J R :=
  ∑ i, u i • A i

omit [Fintype J] [DecidableEq J] in
private theorem combo_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    (u : Fin t → R) (A : Fin t → Sq J R) :
    (combo u A).map f = combo (f ∘ u) (fun i => (A i).map f) := by
  ext
  simp only [combo, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Function.comp_apply, map_sum, map_mul]

private def test {R : Type} [CommRing R] (u : Fin t → R) (A : Fin t → Sq J R)
    (B : Fin t → Sq (Fin s) R) (v : J → R) : J → R :=
  (Polynomial.aeval (combo u A) (combo u B).charpoly).mulVec v

private theorem test_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    (u : Fin t → R) (A : Fin t → Sq J R) (B : Fin t → Sq (Fin s) R) (v : J → R) (j : J) :
    f (test u A B v j) =
      test (f ∘ u) (fun i => (A i).map f) (fun i => (B i).map f) (f ∘ v) j := by
  have he : (algebraMap R' (Sq J R')).comp f = f.mapMatrix.comp (algebraMap R (Sq J R)) := by
    ext x i k
    by_cases h : i = k <;> simp [Algebra.algebraMap_eq_smul_one, h]
  unfold test
  rw [f.map_mulVec, ← combo_map, ← combo_map, Matrix.charpoly_map]
  exact congrArg (fun C : Sq J R' => C.mulVec (f ∘ v) j)
    (Polynomial.map_aeval_eq_aeval_map he _ _)

private theorem grid (J : Type) [Fintype J] [DecidableEq J] (t s : ℕ) :
    ∃ L : ℕ, ∀ (A : Fin t → Sq J ℂ) (B : Fin t → Sq (Fin s) ℂ) (v : J → ℂ),
      (∀ u : Fin t → Fin L, test (fun i => ((u i).val:ℂ)) A B v = 0) →
      ∀ u : Fin t → ℂ, test u A B v = 0 := by
  classical
  let D := (Fin t → Sq J ℂ) × (Fin t → Sq (Fin s) ℂ) × (J → ℂ)
  let R := D → ℂ
  let P := MvPolynomial (Fin t) R
  let a : Fin t → Sq J P := fun i j k => MvPolynomial.C (fun d => d.1 i j k)
  let b : Fin t → Sq (Fin s) P := fun i j k => MvPolynomial.C (fun d => d.2.1 i j k)
  let w : J → P := fun j => MvPolynomial.C (fun d => d.2.2 j)
  let p := test MvPolynomial.X a b w
  obtain ⟨L, hL⟩ := Finite.exists_le (fun j => (p j).totalDegree)
  refine ⟨L+1, fun A B v h u => funext fun j => ?_⟩
  let f := Pi.evalRingHom (fun _ : D => ℂ) (A, B, v)
  let q := MvPolynomial.map f (p j)
  have he (y : Fin t → ℂ) : MvPolynomial.eval y q = test y A B v j := by
    let g := MvPolynomial.eval₂Hom f y
    rw [show MvPolynomial.eval y q = g (p j) from (MvPolynomial.eval₂_eq_eval_map _ _ _).symm]
    change g (test MvPolynomial.X a b w j) = _
    rw [test_map]
    congr 1
    · ext; simp [g]
    · ext; simp [g, a, f]
    · ext; simp [g, b, f]
    · ext; simp [g, w, f]
  let e : Fin (L+1) ↪ ℂ := ⟨fun k => k.val, fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  have hz : q = 0 := by
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset q (fun _ => Finset.univ.map e)
    · intro i
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact ((MvPolynomial.degreeOf_le_totalDegree q i).trans
        (Finset.sup_mono (MvPolynomial.support_map_subset f (p j)))).trans_lt (Nat.lt_succ_of_le (hL j))
    intro y hy
    choose c _ hc using fun i => Finset.mem_map.mp (hy i)
    rw [he, ← show (fun i => ((c i).val:ℂ)) = y from funext hc, h]
    rfl
  rw [← he, hz, map_zero]
  rfl

private theorem cayley (X : Sq J ℂ) {S : Submodule ℂ (J → ℂ)}
    (h : ∀ v ∈ S, X.mulVecLin v ∈ S) {v : J → ℂ} (hv : v ∈ S) :
    (Polynomial.aeval X (X.mulVecLin.restrict h).charpoly).mulVec v = 0 := by
  let L := X.mulVecLin.restrict h
  let w : S := ⟨v, hv⟩
  have he (k : ℕ) : ((L^k) w).val = (X^k).mulVec v := by
    induction k with
    | zero => simp [w]
    | succ k ih =>
      rw [pow_succ', pow_succ', ← mulVec_mulVec, ← ih]
      rfl
  have ha (p : Polynomial ℂ) : S.subtype ((Polynomial.aeval L p) w) =
      (Polynomial.aeval X p).mulVec v := by
    simp only [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul, sum_mulVec, smul_mulVec, Submodule.subtype_apply, he]
  rw [← ha, LinearMap.aeval_self_charpoly]
  rfl

omit [DecidableEq J] in
private theorem combo_stable {S : Submodule ℂ (J → ℂ)} {A : Fin t → Sq J ℂ}
    (h : ∀ i v, v ∈ S → (A i).mulVecLin v ∈ S) (u : Fin t → ℂ) :
    ∀ v ∈ S, (combo u A).mulVecLin v ∈ S := by
  intro v hv
  change (combo u A).mulVec v ∈ S
  simp only [combo, sum_mulVec, smul_mulVec]
  exact S.sum_mem fun i _ => S.smul_mem _ (h i v hv)

omit [DecidableEq J] in
private theorem charpoly_combo {S : Submodule ℂ (J → ℂ)} {A : Fin t → Sq J ℂ}
    (h : ∀ i v, v ∈ S → (A i).mulVecLin v ∈ S) (u : Fin t → ℂ)
    (b : Module.Basis (Fin s) ℂ S) :
    (combo u (fun i => LinearMap.toMatrix b b ((A i).mulVecLin.restrict (h i)))).charpoly =
      ((combo u A).mulVecLin.restrict (combo_stable h u)).charpoly := by
  let L := ∑ i, u i • (A i).mulVecLin.restrict (h i)
  have he : (combo u A).mulVecLin.restrict (combo_stable h u) = L := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (combo u A).mulVec v.val = S.subtype (L v)
    simp only [combo, L, sum_mulVec, smul_mulVec, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    rfl
  rw [he, ← LinearMap.charpoly_toMatrix L b]
  simp only [L, combo, map_sum, map_smul]

omit [DecidableEq J] [Fintype J] in
private theorem combo_bound {A : Fin t → Sq J ℤ} {H L : ℕ}
    (h : ∀ i j k, ‖(A i j k : ℂ)‖ ≤ H) (u : Fin t → Fin L) (j k : J) :
    ‖((combo (fun i => ((u i).val:ℤ)) A j k : ℤ):ℂ)‖ ≤ (t*L*H : ℕ) := by
  simp only [combo, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _ : Fin t, (L:ℝ)*H) ?_ ?_)
  · apply Finset.sum_le_sum
    intro i _
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.mpr (u i).isLt.le) (h i j k) (norm_nonneg _) (Nat.cast_nonneg _)
  simp [mul_assoc]

private theorem aeval_congr {X Y : Sq J ℂ} (he : X = Y) {S : Submodule ℂ (J → ℂ)}
    (hX : ∀ v ∈ S, X.mulVecLin v ∈ S) (hY : ∀ v ∈ S, Y.mulVecLin v ∈ S) :
    Polynomial.aeval X (X.mulVecLin.restrict hX).charpoly =
      Polynomial.aeval Y (Y.mulVecLin.restrict hY).charpoly := by subst Y; rfl

local notation "ℤℂ" => Int.castRingHom ℂ

/-- All restricted Cayley–Hamilton equations on the complex span hold on one
integer kernel containing the invariant rational subspace. -/
theorem restricted_equations (J : Type) [Fintype J] [DecidableEq J] :
    ∃ C e : ℕ, ∀ (n : ℕ) (T : Fin n → Matrix J J ℤ) (H : ℕ),
      (∀ i j k, ‖(T i j k : ℂ)‖ ≤ H) → ∀ S : Submodule ℂ (J → ℂ),
      (∀ σ : ℂ ≃+* ℂ, ∀ x ∈ S, σ ∘ x ∈ S) → (∀ i v, v ∈ S → ((T i).map ℤℂ).mulVec v ∈ S) →
      ∃ (I : Type) (M : Matrix I J ℤ), (∀ i j, |(M i j : ℝ)| ≤ (C*(1+H)^e : ℕ)) ∧
        S ≤ IntegerKernel.kernel M ∧ ∀ X ∈ Submodule.span ℂ (range fun i => (T i).map ℤℂ),
          ∀ (hX : ∀ v ∈ S, X.mulVecLin v ∈ S) v, v ∈ IntegerKernel.kernel M →
            (Polynomial.aeval X (X.mulVecLin.restrict hX).charpoly).mulVec v = 0 := by
  classical
  let m := Fintype.card J
  choose l hl using grid J
  obtain ⟨d, hd⟩ := Finite.exists_le (fun i : Fin (m*m+1) × Fin (m+1) => i.1.val * l i.1.val i.2.val)
  obtain ⟨C, e, hC⟩ := restricted_bound J
  refine ⟨C*(1+d)^e, e, fun n T H hH S hS hT => ?_⟩
  let W := Submodule.span ℂ (range fun i => (T i).map ℤℂ)
  let t := Module.finrank ℂ W
  let s := Module.finrank ℂ S
  have ht : t ≤ m*m := by simpa [t, m, Module.finrank_matrix] using W.finrank_le
  have hs : s ≤ m := by simpa [s, m] using S.finrank_le
  obtain ⟨A, hA, heA, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (range fun i => (T i).map ℤℂ)
  choose p hp using hA
  have hg (i : Fin t) (v) (hv : v ∈ S) : (A i).mulVecLin v ∈ S := by rw [← hp]; exact hT _ _ hv
  let b := Module.finBasis ℂ S
  let B := fun i => LinearMap.toMatrix b b ((A i).mulVecLin.restrict (hg i))
  let L := l t s
  have hd' : t*L ≤ d := hd (⟨t, Nat.lt_succ_of_le ht⟩, ⟨s, Nat.lt_succ_of_le hs⟩)
  let G := Fin t → Fin L
  let u := fun (g : G) i => ((g i).val:ℂ)
  let X := fun g : G => combo (fun i => ((g i).val:ℤ)) (T ∘ p)
  have heX (g) : (X g).map ℤℂ = combo (u g) A := by
    unfold X
    rw [combo_map]
    congr 1
    exact funext hp
  have hX (g) : ∀ v ∈ S, ((X g).map ℤℂ).mulVecLin v ∈ S := by rw [heX]; exact combo_stable hg _
  choose Y hY hsize using fun g => hC (X g) S hS (hX g) (t*L*H)
    (combo_bound (fun i => hH (p i)) g)
  let M : Matrix (G × J) J ℤ := fun i j => Y i.1 i.2 j
  have hM (v) : v ∈ IntegerKernel.kernel M ↔ ∀ g, ((Y g).map ℤℂ).mulVec v = 0 := by
    change (M.map ℤℂ).mulVec v = 0 ↔ _
    exact ⟨fun h g => funext fun j => congrFun h (g, j), fun h => funext fun i => congrFun (h i.1) i.2⟩
  refine ⟨G × J, M, ?_, ?_, ?_⟩
  · intro i j
    rw [← Complex.norm_intCast]
    refine (hsize i.1 i.2 j).trans (Nat.cast_le.mpr ?_)
    rw [mul_assoc C, ← mul_pow]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right H hd') 1).trans (by nlinarith)
  · intro v hv
    exact (hM v).mpr fun g => by rw [hY]; exact cayley _ _ hv
  intro D hD hInv v hv
  rw [← heA] at hD
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hD
  have htest (y) : test y A B v =
      (Polynomial.aeval (combo y A) ((combo y A).mulVecLin.restrict (combo_stable hg y)).charpoly).mulVec v := by
    unfold test B
    rw [charpoly_combo]
  have ht' : test x A B v = 0 := by
    apply hl t s A B v _ x
    intro g
    have h := (hM v).mp hv g
    rw [hY, aeval_congr (heX g) (hX g) (combo_stable hg (u g)), ← htest] at h
    exact h
  rw [htest, aeval_congr (show combo x A = D from hx) (combo_stable hg x) hInv] at ht'
  exact ht'

/-- If an operator in the span kills the invariant space, its power with exponent
the dimension of that space kills every vector of the enlarged kernel. -/
theorem restricted_kernel (J : Type) [Fintype J] [DecidableEq J] :
    ∃ C e : ℕ, ∀ (n : ℕ) (T : Fin n → Matrix J J ℤ) (H : ℕ),
      (∀ i j k, ‖(T i j k : ℂ)‖ ≤ H) → ∀ S : Submodule ℂ (J → ℂ),
      (∀ σ : ℂ ≃+* ℂ, ∀ x ∈ S, σ ∘ x ∈ S) → (∀ i v, v ∈ S → ((T i).map ℤℂ).mulVec v ∈ S) →
      ∃ (I : Type) (M : Matrix I J ℤ), (∀ i j, |(M i j : ℝ)| ≤ (C*(1+H)^e : ℕ)) ∧
        S ≤ IntegerKernel.kernel M ∧ ∀ D ∈ Submodule.span ℂ (range fun i => (T i).map ℤℂ),
          (∀ v ∈ S, D.mulVec v = 0) → ∀ v ∈ IntegerKernel.kernel M, (D^(Module.finrank ℂ S)).mulVec v = 0 := by
  obtain ⟨C, e, h⟩ := restricted_equations J
  refine ⟨C, e, fun n T H hH S hS hT => ?_⟩
  obtain ⟨I, M, hm, hs, he⟩ := h n T H hH S hS hT
  refine ⟨I, M, hm, hs, fun D hD hz v hv => ?_⟩
  have hi (w) (hw : w ∈ S) : D.mulVecLin w ∈ S := by
    change D.mulVec w ∈ S
    rw [hz w hw]
    exact S.zero_mem
  have hd : D.mulVecLin.restrict hi = 0 := LinearMap.ext fun w => Subtype.ext (hz w.val w.property)
  simpa only [hd, LinearMap.charpoly_zero, map_pow, Polynomial.aeval_X] using he D hD hi v hv

end
end ZilberPink.Coordinates.QuadraticLie

/-!
## Bounding all Hodge tensors using the grading and its commutators

The auxiliary directions need not belong to the point Lie algebra.
Their infinitesimal action preserves the span of the Hodge vectors.
Interpolation on this span and semisimplicity of the circle grading
give small integral equations for the Hodge vectors of each weight.
-/

namespace ZilberPink.Coordinates.QuadraticLie

open Matrix Tensor Set
open private rational_hodge from ZilberPink.HodgeHeight.Grading
noncomputable section
variable {r m k : ℕ} {B : Mat r} {w p : ℤ} {a : Fin r → ℤ}
local notation "W" => Word r m k
local notation "ℤℂ" => Int.castRingHom ℂ

/-- Add the missing weight support conditions before extracting an integral basis. -/
private theorem basis_of_kernel {I : Type} (M : Matrix I W ℤ) (L : ℕ)
    (hL : ∀ i j, |(M i j : ℝ)| ≤ L)
    (hS : Submodule.span ℂ (hodgeVectors w a B m k p) ≤ IntegerKernel.kernel M)
    (hD : ∀ v ∈ IntegerKernel.kernel M, Balanced w a B v) :
    BasisBound (hodgeVectors w a B m k p) (((1+2*Fintype.card W)*(2+L))^(3^Fintype.card W)) := by
  let N : Matrix (I ⊕ {s : W // w * degree s ≠ p}) W ℤ :=
    Sum.elim (fun i => M i) (fun j s => if s = j.val then 1 else 0)
  have hN : ∀ i j, |(N i j : ℝ)| ≤ 1+L := by
    rintro (i|s) j
    · exact (hL i j).trans (le_add_of_nonneg_left zero_le_one)
    · change |((if j = s.val then 1 else 0 : ℤ) : ℝ)| ≤ _
      split <;> simp
      positivity
  let K := IntegerKernel.kernel N
  have he (v : W → ℂ) : v ∈ K ↔ v ∈ IntegerKernel.kernel M ∧ HomogeneousWeight w p v := by
    have hw (j : {s : W // w * degree s ≠ p}) : (N.map ℤℂ).mulVec v (.inr j) = v j.val := by
      change (∑ s, ((if s = j.val then 1 else 0 : ℤ):ℂ) * v s) = _
      simp [apply_ite]
    change (N.map ℤℂ).mulVec v = 0 ↔ (M.map ℤℂ).mulVec v = 0 ∧ _
    constructor
    · intro hv
      refine ⟨funext fun i => congrFun hv (.inl i), fun s hs => ?_⟩
      by_contra hn
      exact hs ((hw ⟨s, hn⟩).symm.trans (congrFun hv (.inr ⟨s, hn⟩)))
    rintro ⟨hh, hv⟩
    funext i
    rcases i with i|s
    · exact congrFun hh i
    rw [hw, Pi.zero_apply]
    exact not_ne_iff.mp (fun h => s.property (hv _ h))
  obtain ⟨b, u, hu, hb⟩ := IntegerKernel.bounded_basis N _ (by positivity) hN
  refine ⟨_, K.subtype ∘ b, b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr Subtype.val_injective),
    fun i => ?_, fun i j => ?_, ?_⟩
  · obtain ⟨hv, hp⟩ := (he _).mp (b i).property
    exact ⟨fun j => ⟨u i j, (hu i j).symm⟩, hD _ hv, hp⟩
  · change ‖(b i).val j‖ ≤ _
    rw [hu, Complex.norm_intCast]
    push_cast
    simpa only [←add_assoc, one_add_one_eq_two] using hb i j
  rw [range_comp, ←Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  exact fun v hv => (he v).mpr ⟨hS (Submodule.subset_span hv), hv.2.2⟩

variable (r m k) in
private theorem level_bound :
    ∃ C e : ℕ, ∀ {w a Q B} (hB : Polarized w a Q B) (R : Submodule ℂ (Mat r)),
      grade w a B ∈ R →
      (∀ X ∈ R, grade w a B * X - X * grade w a B ∈ lieSpace (rational_pointGroup w a B hB.basis)) →
      ∀ (n : ℕ) (T : Fin n → Matrix (Fin r) (Fin r) ℤ), Submodule.span ℂ (range fun i => (T i).map ℤℂ) = R →
      ∀ H : ℕ, (∀ i j t, ‖(T i j t : ℂ)‖ ≤ H) → ∀ p, BasisBound (hodgeVectors w a B m k p) (C*(1+H)^e) := by
  obtain ⟨C, e, h⟩ := restricted_kernel W
  let d := r*r*(k*m)
  let l := Fintype.card W
  refine ⟨((1+2*l)*(2+C*(1+d)^e))^(3^l), e*(3^l), ?_⟩
  intro w a Q B hB R hg hx n T ht H hH p
  let S := Submodule.span ℂ (hodgeVectors w a B m k p)
  let D := diff m k (grade w a B)
  choose A hA ha using fun i => exists_integral_tensor_derivative m k (T i) (hH i)
  have he (i) : (A i).map ℤℂ = diff m k ((T i).map ℤℂ) :=
    ext_iff_mulVec.mpr fun v => funext fun j => (ha i v j).unique (diff_flow _ v j)
  have hd : D ∈ Submodule.span ℂ (range fun i => (A i).map ℤℂ) := by
    rw [show (fun i => (A i).map ℤℂ) = diff m k ∘ (fun i => (T i).map ℤℂ) from funext he,
      range_comp, ←Submodule.map_span, ht]
    exact ⟨_, hg, rfl⟩
  have hz : S ≤ D.mulVecLin.ker :=
    Submodule.span_le.mpr (fun v hv => diff_grade_zero hB.basis hv.2.1)
  have hs (i) : S ≤ S.comap ((A i).map ℤℂ).mulVecLin := by
    apply Submodule.span_le.mpr
    intro v hv
    have hi : FixedSpan.Integral (diff m k ((T i).map ℤℂ)) := by
      rw [←he]
      exact fun s t => ⟨A i s t, rfl⟩
    rw [he]
    exact Submodule.subset_span (diff_hodge hB (hx _ (ht ▸ Submodule.subset_span (mem_range_self i))) hi hv)
  obtain ⟨I, M, hM, hS, hD⟩ := h n A (d*H) (by simpa only [Nat.cast_mul, d] using hA)
    S rational_hodge hs
  apply (basis_of_kernel M _ hM hS (fun v hv => balanced_of_diff_pow hB.basis (hD D hd hz v hv))).mono
  rw [pow_mul, ←mul_pow, mul_assoc (1+2*l)]
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul_left
  rw [add_mul 2, mul_assoc C, ←mul_pow]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith only []) _))

theorem height_of_span (r : ℕ) (w : ℤ) (a : Fin r → ℤ) :
    ∃ C e : ℕ, ∀ {Q B} (hB : Polarized w a Q B) (R : Submodule ℂ (Mat r)),
      grade w a B ∈ R →
      (∀ X ∈ R, grade w a B * X - X * grade w a B ∈ lieSpace (rational_pointGroup w a B hB.basis)) →
      ∀ (n : ℕ) (T : Fin n → Matrix (Fin r) (Fin r) ℤ), Submodule.span ℂ (range fun i => (T i).map ℤℂ) = R →
      ∀ H : ℕ, (∀ i j t, ‖(T i j t : ℂ)‖ ≤ H) → pointBasisHeight w a B ≤ C*(1+H)^e := by
  let t := basisFormats r (MatrixWords.characterDegree w a)
  choose C e h using level_bound r t.1
  let s := Finset.range (t.2+1)
  refine ⟨max 2 (s.sup C), s.sup e, fun {_ _} hB R hg hx n T ht H hH => ?_⟩
  apply basisHeight_le
  refine ⟨(le_max_left _ _).trans (Nat.le_mul_of_pos_right _ (by positivity)), fun j hj p => ?_⟩
  have hj' : j ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  exact (h j hB R hg hx n T ht H hH p).mono (Nat.mul_le_mul
    ((Finset.le_sup hj').trans (le_max_right _ _)) (Nat.pow_le_pow_right (by omega) (Finset.le_sup hj')))

theorem pointBasisHeight_bound (r : ℕ) (w : ℤ) (a : Fin r → ℤ) :
    ∃ C e : ℕ, ∀ {Q B} (_hB : Polarized w a Q B) (n : ℕ) (T : Fin n → Matrix (Fin r) (Fin r) ℤ),
      Submodule.span ℂ (range fun i => (T i).map ℤℂ) = space (pointGroup w a B) →
      ∀ H : ℕ, (∀ i j t, ‖(T i j t : ℂ)‖ ≤ H) → pointBasisHeight w a B ≤ C*(1+H)^e := by
  obtain ⟨C, e, h⟩ := height_of_span r w a
  refine ⟨C, e, fun {Q B} hB => ?_⟩
  let G := rational_pointGroup w a B hB.basis
  have hg : grade w a B ∈ lieSpace G := grade_mem_lie w a B hB.basis
  apply h hB _ (lie_le G hg)
  intro X hx
  simpa only [neg_sub] using (lieSpace G).neg_mem (normalizes G X hx _ hg)

end
end ZilberPink.Coordinates.QuadraticLie
