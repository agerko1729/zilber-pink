import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-!
# Rank of polynomial evaluations on a set of samples

Divide by vanishing relations in graded lexicographic order.
In each remaining monomial at most d exponents can reach the
degree bound for the relations.
-/

namespace ZilberPink.IncidenceCount

open MvPolynomial MonomialOrder
noncomputable section

variable {ι : Type} {h d b : ℕ}

def space (w : ι → Fin h → ℂ) (L : ℕ) : Submodule ℂ (ι → ℂ) :=
  (restrictTotalDegree (Fin h) ℂ L).map (aeval (fun i s => w s i)).toLinearMap

theorem eval_sample (w : ι → Fin h → ℂ) (P : MvPolynomial (Fin h) ℂ) (s : ι) :
    aeval (fun i t => w t i) P s = eval (w s) P :=
  comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ : ι => ℂ) s) P

private def box (b L : ℕ) (J : Finset (Fin h)) : Finset (Fin h →₀ ℕ) :=
  (Fintype.piFinset fun i => Finset.range (if i ∈ J then L+1 else b+1)).image
    Finsupp.equivFunOnFinite.symm

private theorem box_card (L : ℕ) (J : Finset (Fin h)) (hJ : J.card ≤ d) :
    (box b L J).card ≤ (b+1)^h*(L+1)^d := by
  unfold box
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset]
  simp only [Finset.card_range]
  calc
    _ ≤ ∏ i : Fin h, (b+1)*(if i ∈ J then L+1 else 1) := by
      apply Finset.prod_le_prod'
      intro i _
      split
      · exact le_mul_of_one_le_left (by omega) (by omega)
      · simp
    _ = (b+1)^h*(L+1)^J.card := by
      rw [Finset.prod_mul_distrib,Finset.prod_ite_mem_eq]
      simp
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hJ)

private def boxes (h d b L : ℕ) : Finset (Fin h →₀ ℕ) :=
  (Finset.univ.filter fun J : Finset (Fin h) => J.card ≤ d).biUnion (box b L)

private theorem boxes_card (h d b L : ℕ) :
    (boxes h d b L).card ≤ 2^h*(b+1)^h*(L+1)^d := by
  let T := Finset.univ.filter fun J : Finset (Fin h) => J.card ≤ d
  have ht : T.card ≤ 2^h := by simpa using Finset.card_le_univ T
  calc
    _ ≤ ∑ J ∈ T, (box b L J).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ T, (b+1)^h*(L+1)^d := Finset.sum_le_sum fun J hJ =>
      box_card L J (Finset.mem_filter.mp hJ).2
    _ ≤ _ := by simpa [mul_assoc] using Nat.mul_le_mul_right ((b+1)^h*(L+1)^d) ht

/-- Only the ambient dimension and the bound on relation degrees enter
the constant. Neither the number of samples nor their values enter it. -/
theorem space_bound (w : ι → Fin h → ℂ) (L : ℕ)
    (hr : ∀ J : Finset (Fin h), d < J.card → ∃ P : MvPolynomial (Fin h) ℂ,
      P ≠ 0 ∧ P.totalDegree ≤ b ∧ P.vars ⊆ J ∧ ∀ s, eval (w s) P = 0) :
    Module.finrank ℂ (space w L) ≤ 2^h*(b+1)^h*(L+1)^d := by
  classical
  let E : MvPolynomial (Fin h) ℂ →ₐ[ℂ] (ι → ℂ) := aeval (fun i s => w s i)
  let S := boxes h d b L
  let U := restrictSupport ℂ (S : Set (Fin h →₀ ℕ))
  let B := {P : MvPolynomial (Fin h) ℂ | P ≠ 0 ∧ E P = 0}
  let T := restrictTotalDegree (Fin h) ℂ L
  have hu : space w L ≤ U.map E.toLinearMap := by
    rintro _ ⟨P,hP,rfl⟩
    have hdeg := (mem_restrictTotalDegree _ _ _).mp hP
    obtain ⟨g,r,he,hg,hm⟩ := degLex.div_set (B:=B)
      (fun _ hp => isUnit_iff_ne_zero.mpr (degLex.leadingCoeff_ne_zero_iff.mpr hp.1)) P
    let q := ∑ t ∈ g.support, g t * t.val
    change P = q + r at he
    have hq : q ∈ T := T.sum_mem fun t _ => by
      apply (mem_restrictTotalDegree _ _ _).mpr
      rw [mul_comm]
      exact (degLex_totalDegree_monotone (hg t)).trans hdeg
    have h₀ : E q = 0 := by
      unfold q
      rw [map_sum]
      exact Finset.sum_eq_zero fun t _ => by rw [map_mul,t.property.2,mul_zero]
    have hrL : r.totalDegree ≤ L := by
      apply (mem_restrictTotalDegree _ _ _).mp
      rw [show r = P - q by rw [he,add_sub_cancel_left]]
      exact T.sub_mem hP hq
    refine ⟨r,?_,?_⟩
    · apply (mem_restrictSupport_iff ℂ).mpr
      intro m hmr
      let J := Finset.univ.filter fun i => b ≤ m i
      have hj : J.card ≤ d := by
        by_contra! hd
        obtain ⟨F,hF,hFb,hFJ,hFw⟩ := hr J hd
        have hf : F ∈ B := ⟨hF,funext fun s => (eval_sample w F s).trans (hFw s)⟩
        apply hm m hmr F hf
        intro i
        have hi := monomial_le_degreeOf i (degLex.degree_mem_support hF)
        by_cases he : i ∈ F.vars
        · exact hi.trans ((degreeOf_le_totalDegree F i).trans (hFb.trans (Finset.mem_filter.mp (hFJ he)).2))
        rw [mem_vars_iff_degreeOf_ne_zero,not_not] at he
        rw [he] at hi
        exact hi.trans (Nat.zero_le _)
      refine Finset.mem_biUnion.mpr ⟨J,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,?_⟩
      refine Finset.mem_image.mpr ⟨Finsupp.equivFunOnFinite m,?_,Finsupp.equivFunOnFinite.symm_apply_apply _⟩
      apply Fintype.mem_piFinset.mpr
      intro i
      apply Finset.mem_range.mpr
      change m i < if i ∈ J then L+1 else b+1
      split
      · exact Nat.lt_succ_of_le ((monomial_le_degreeOf i hmr).trans ((degreeOf_le_totalDegree r i).trans hrL))
      · rename_i hi
        simp [J] at hi
        omega
    change E r = E P
    rw [he,map_add,h₀,zero_add]
  let e : Module.Basis S ℂ U := basisRestrictSupport ℂ _
  haveI : Module.Finite ℂ U := Module.Finite.of_basis e
  calc
    _ ≤ Module.finrank ℂ U := (Submodule.finrank_mono hu).trans (Submodule.finrank_map_le _ _)
    _ = S.card := by rw [Module.finrank_eq_card_basis e,Fintype.card_coe]
    _ ≤ _ := boxes_card h d b L

end
end ZilberPink.IncidenceCount

/-!
# Monomial evaluation columns in chosen coordinates

An integer sample gives integer columns of controlled size.
A dependence among the columns gives a polynomial relation
supported on the chosen coordinates.
-/

namespace ZilberPink.IncidenceCount

open MvPolynomial
noncomputable section
variable {ι : Type} {h L : ℕ} {J : Finset (Fin h)}

/-- A nonzero polynomial relation of bounded degree in the coordinates of `J`. -/
def Dependent (w : ι → Fin h → ℂ) (b : ℕ) (J : Finset (Fin h)) : Prop :=
  ∃ P : MvPolynomial (Fin h) ℂ,
    P ≠ 0 ∧ P.totalDegree ≤ b ∧ P.vars ⊆ J ∧ ∀ s, eval (w s) P = 0

abbrev Column (J : Finset (Fin h)) (L : ℕ) := J → Fin (L+1)

theorem column_card (J : Finset (Fin h)) (L : ℕ) : Fintype.card (Column J L) = (L+1)^J.card := by
  simp [Column]

def column (j : Column J L) : MvPolynomial (Fin h) ℂ :=
  ∏ i : J, X i.val ^ (j i).val

theorem column_degree (j : Column J L) : (column j).totalDegree ≤ h*L := by
  calc
    _ ≤ ∑ i : J, (j i).val := by
      simpa [column] using totalDegree_finsetProd Finset.univ (fun i : J => (X i.val : MvPolynomial _ ℂ) ^ (j i).val)
    _ ≤ ∑ _ : J, L := Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (j i).isLt
    _ ≤ _ := by simpa using Nat.mul_le_mul_right L (Finset.card_le_univ J)

def values (w : ι → Fin h → ℤ) (j : Column J L) (s : ι) : ℤ :=
  ∏ i : J, w s i ^ (j i).val

theorem eval_column (w : ι → Fin h → ℤ) (j : Column J L) (s : ι) :
    eval (fun i => (w s i:ℂ)) (column j) = (values w j s:ℂ) := by
  simp [column,values]

theorem values_bound (w : ι → Fin h → ℤ) {X : ℝ} (hX : 1 ≤ X) (hw : ∀ s i, ‖(w s i:ℂ)‖ ≤ X)
    (j : Column J L) (s : ι) : ‖(values w j s:ℂ)‖ ≤ X^(h*L) := by
  simp only [values,Int.cast_prod,Int.cast_pow,norm_prod,norm_pow]
  calc
    _ ≤ ∏ _ : J, X^L := Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ =>
      (pow_le_pow_left₀ (norm_nonneg _) (hw s i) _).trans (pow_le_pow_right₀ hX (Nat.le_of_lt_succ (j i).isLt)))
    _ = X^(J.card*L) := by simp [←pow_mul,mul_comm]
    _ ≤ _ := pow_le_pow_right₀ hX (Nat.mul_le_mul_right L (by simpa using Finset.card_le_univ J))

theorem column_mem_space (w : ι → Fin h → ℂ) (j : Column J L) :
    (fun s => eval (w s) (column j)) ∈ space w (h*L) :=
  ⟨column j,(mem_restrictTotalDegree _ _ _).mpr (column_degree j),funext (eval_sample w (column j))⟩

theorem dependent_of_columns (w : ι → Fin h → ℂ)
    (hn : ¬LinearIndependent ℂ (fun (j : Column J L) s => eval (w s) (column j))) :
    Dependent w (h*L) J := by
  classical
  obtain ⟨c,hc,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  let e (j : Column J L) : J →₀ ℕ := Finsupp.indicator Finset.univ (fun t _ => (j t).val)
  have he : Function.Injective e := by
    intro j k h
    funext t
    apply Fin.ext
    simpa [e,Finsupp.indicator] using DFunLike.congr_fun h t
  let f := (basisMonomials J ℂ) ∘ e
  let P := ∑ j, c j • f j
  have hP : P ≠ 0 := fun h => hi
    (Fintype.linearIndependent_iff.mp ((basisMonomials J ℂ).linearIndependent.comp e he) c h i)
  let ρ := rename (R:=ℂ) (fun t : J => t.val)
  have hρ (j : Column J L) : ρ (f j) = column j := by
    simp only [f,Function.comp_apply,coe_basisMonomials,e]
    rw [←prod_X_pow (fun i : J => (j i).val) Finset.univ]
    simp [ρ,column]
  have hs : ρ P = ∑ j, c j • column j := by simp [P,hρ]
  refine ⟨ρ P,?_,?_,?_,?_⟩
  · exact fun h => hP (rename_injective _ Subtype.val_injective (h.trans (map_zero ρ).symm))
  · rw [hs,←mem_restrictTotalDegree]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      ((mem_restrictTotalDegree _ _ _).mpr (column_degree j))
  · intro t ht
    obtain ⟨j,_,rfl⟩ := mem_vars_rename _ _ ht
    exact j.property
  intro s
  change aeval (w s) (ρ P) = 0
  rw [hs,map_sum]
  simpa only [map_smul,aeval_eq_eval,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using congrFun hc s

theorem dependent_of_values (w : ι → Fin h → ℤ)
    (hn : ¬LinearIndependent ℂ (fun (j : Column J L) s => (values w j s:ℂ))) :
    Dependent (fun s i => (w s i:ℂ)) (h*L) J := by
  apply dependent_of_columns
  simpa only [eval_column] using hn

end
end ZilberPink.IncidenceCount

/-!
# Polynomial relations from two correspondence equations

The two target periods may use the same source or different ones.
Clearing denominators leaves a polynomial in the free periods and
the matrix entries. Sampling the free periods on a grid suffices.
-/

namespace ZilberPink.IncidenceCount

noncomputable section
variable {k d h L : ℕ}

abbrev Box (k L : ℕ) := Fin k → Fin (L+1)
abbrev Slots (h : ℕ) := Fin 2 → Fin 2 → Fin 2 → Fin h

def mon (x : Fin k → ℂ) (e : Box k L) : ℂ := ∏ i, (x i)^(e i).val

def row {R : Type} [CommSemiring R] (l : Slots h) (a : Fin h → R) (t : R) (i j : Fin 2) : R :=
  a (l i j 0)*t + a (l i j 1)

def Incidence (src : Fin 2 → Fin d) (l : Slots h) (a : Fin h → ℂ) (x : Fin (d+2) → ℂ) : Prop :=
  ∀ i, row l a (x ((src i).castAdd 2)) i 0 = x (Fin.natAdd d i)*row l a (x ((src i).castAdd 2)) i 1 ∧
    row l a (x ((src i).castAdd 2)) i 1 ≠ 0

open MvPolynomial

private theorem grid_relation {I U : Type} [Fintype U] (V : Submodule ℂ (I → ℂ)) [Module.Finite ℂ V]
    (P : U → I → MvPolynomial (Fin d) ℂ) (D : ℕ)
    (hD : ∀ j s, (P j s).totalDegree ≤ D) (hV : ∀ j t, (fun s => eval t (P j s)) ∈ V)
    (hc : (D+1)^d*Module.finrank ℂ V < Fintype.card U) :
    ∃ c : U → ℂ, (∃ j, c j ≠ 0) ∧ ∀ s t, ∑ j, c j*eval t (P j s) = 0 := by
  classical
  let f : Fin (D+1) → ℂ := fun i => (i.val:ℂ)
  have hi : Function.Injective f := Nat.cast_injective.comp Fin.val_injective
  let a : U → Box d D → V := fun j i => ⟨_,hV j (f ∘ i)⟩
  have hn : ¬ LinearIndependent ℂ a := by
    intro h
    have hh := h.fintype_card_le_finrank
    rw [Module.finrank_pi_fintype] at hh
    exact hc.not_ge (by simpa [Box] using hh)
  obtain ⟨c,hc',h₀⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨c,h₀,fun s t => ?_⟩
  let p := ∑ j, C (c j) * P j s
  have he (u) : eval u p = ∑ j, c j*eval u (P j s) := by simp [p]
  have hd : p.totalDegree ≤ D := totalDegree_finsetSum_le (fun j _ =>
    (totalDegree_mul ..).trans (by simpa using hD j s))
  have hz : p = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset p (fun _ => Finset.univ.image f)
    · intro i
      rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]
      exact ((p.degreeOf_le_totalDegree i).trans hd).trans_lt (Nat.lt_succ_self _)
    intro u hu
    choose i _ hi' using fun j => Finset.mem_image.mp (hu j)
    have hm := congrArg (fun v : Box d D → V => (v i).val s) hc'
    rw [←show f ∘ i = u from funext hi',he]
    simpa [a,Finset.sum_apply] using hm
  rw [←he,hz,map_zero]

variable (src : Fin 2 → Fin d) (l : Slots h)

private def factor {R : Type} [CommSemiring R] (a : Fin h → R) (t : Fin d → R)
    (i : Fin 2) (n : Fin (L+1)) :=
  row l a (t (src i)) i 0 ^ n.val * row l a (t (src i)) i 1 ^ (L-n.val)

private def product {R : Type} [CommSemiring R] (a : Fin h → R) (t : Fin d → R) (e : Box (d+2) L) :=
  (∏ j, t j ^ (e (j.castAdd 2)).val) * ∏ i, factor src l a t i (e (Fin.natAdd d i))

private def head (x : Fin (d+2) → ℂ) (j : Fin d) := x (j.castAdd 2)

private theorem product_eval (a : Fin h → ℂ) (e : Box (d+2) L) {x : Fin (d+2) → ℂ}
    (hx : Incidence src l a x) :
    product src l a (head x) e = mon x e * ∏ i, row l a (head x (src i)) i 1 ^ L := by
  have he (i : Fin 2) (n : Fin (L+1)) :
      factor src l a (head x) i n = x (Fin.natAdd d i)^n.val * row l a (head x (src i)) i 1^L := by
    rw [factor,head,(hx i).1,mul_pow,mul_assoc,←pow_add,Nat.add_sub_of_le (by omega : n.val ≤ L)]
  rw [product,mon,Fin.prod_univ_add (a:=d) (b:=2)]
  simp only [he,Finset.prod_mul_distrib,mul_assoc,head]

/-- Apply the same calculation with either the periods or the
entries as indeterminates. In both cases each row is linear. -/
private theorem degree_product (a : Fin h → MvPolynomial (Fin k) ℂ) (t : Fin d → MvPolynomial (Fin k) ℂ)
    (e : Box (d+2) L) {m : ℕ} (ht : ∀ j, (t j).totalDegree ≤ m)
    (hr : ∀ i j, (row l a (t (src i)) i j).totalDegree ≤ 1) :
    (product src l a t e).totalDegree ≤ d*(L*m)+2*L := by
  have hf (i : Fin 2) (n : Fin (L+1)) : (factor src l a t i n).totalDegree ≤ L := by
    have hr' (j : Fin 2) (k : ℕ) : (row l a (t (src i)) i j ^ k).totalDegree ≤ k :=
      (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left k (hr i j))
    exact (totalDegree_mul ..).trans ((Nat.add_le_add (hr' 0 n) (hr' 1 (L-n))).trans (by omega))
  refine (totalDegree_mul ..).trans (Nat.add_le_add ?_ ?_)
  · refine (totalDegree_finsetProd ..).trans ?_
    calc
      _ ≤ ∑ _ : Fin d, L*m := Finset.sum_le_sum fun i _ =>
        (totalDegree_pow ..).trans (Nat.mul_le_mul (Nat.le_of_lt_succ (e (i.castAdd 2)).isLt) (ht i))
      _ = _ := by simp
  refine (totalDegree_finsetProd ..).trans ?_
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hf i (e (Fin.natAdd d i)))

private theorem eval_product (a : Fin h → MvPolynomial (Fin k) ℂ) (t : Fin d → MvPolynomial (Fin k) ℂ)
    (e : Box (d+2) L) (v : Fin k → ℂ) :
    eval v (product src l a t e) = product src l (fun i => eval v (a i)) (fun j => eval v (t j)) e := by
  simp [product,factor,row]

variable {I U : Type} [Fintype I] [Fintype U]

theorem incidence_relation (w : I → Fin h → ℂ) (x : I → Fin (d+2) → ℂ)
    (hi : ∀ i, Incidence src l (w i) (x i)) (M : U → MvPolynomial (Fin h) ℂ)
    (D : ℕ) (hD : ∀ j, (M j).totalDegree ≤ D)
    (hc : ((d+2)*L+1)^d*Module.finrank ℂ (space w (D+2*L)) < Fintype.card U * (L+1)^(d+2)) :
    ∃ c : U → Box (d+2) L → ℂ, (∃ j, c j ≠ 0) ∧
      ∀ i, ∑ j, (∑ e, c j e * mon (x i) e) * eval (w i) (M j) = 0 := by
  classical
  let P (j : U × Box (d+2) L) (s : I) :=
    C (eval (w s) (M j.1)) * product src l (fun i => C (w s i)) X j.2
  have hd (j : U × Box (d+2) L) (s : I) : (P j s).totalDegree ≤ (d+2)*L := by
    have h := degree_product src l (fun i => C (w s i)) X j.2 (m:=1) (by simp) (by
      intro i k
      exact (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (by simp)) (by simp)))
    exact (totalDegree_mul ..).trans (by simpa [Nat.add_mul] using h)
  have hv (j : U × Box (d+2) L) (t : Fin d → ℂ) : (fun s => eval t (P j s)) ∈ space w (D+2*L) := by
    let Q := M j.1 * product src l X (fun i => C (t i)) j.2
    refine ⟨Q,?_,?_⟩
    · apply (mem_restrictTotalDegree ..).mpr
      have h := degree_product src l X (fun i => C (t i)) j.2 (m:=0) (by simp) (by
        intro i k
        exact (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (by simp)) (by simp)))
      exact (totalDegree_mul ..).trans (Nat.add_le_add (hD j.1) (by simpa using h))
    funext s
    change aeval (fun i s => w s i) Q s = _
    simp only [eval_sample,Q,P,map_mul,eval_C,eval_product,eval_X]
  obtain ⟨c,⟨⟨j,e⟩,he⟩,hs⟩ := grid_relation _ P _ hd hv (by simpa [Box] using hc)
  refine ⟨fun j e => c (j,e),⟨j,fun hz => he (congrFun hz e)⟩,fun i => ?_⟩
  have hn : (∏ j, row l (w i) (head (x i) (src j)) j 1 ^ L) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero L ((hi i) j).2)
  apply (mul_eq_zero.mp ?_).resolve_right hn
  have hh := hs i (head (x i))
  rw [Fintype.sum_prod_type] at hh
  simp only [P,map_mul,eval_C,eval_product,eval_X,product_eval src l (w i) _ (hi i)] at hh
  rw [←hh,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  ring

end
end ZilberPink.IncidenceCount
