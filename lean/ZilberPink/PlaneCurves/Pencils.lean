import Mathlib.RingTheory.Polynomial.Resultant.Basic
import ZilberPink.CycloComponents

/-!
# Degree of a Sylvester determinant with a common denominator

The columns of the two pencils contain the same d translates
of the denominator. Any term of total degree greater than d
repeats a column. The two pure top terms are determinants.
-/

namespace ZilberPink.IncidenceCount.PencilForm
open MvPolynomial
noncomputable section

variable {d : ℕ}
abbrev I (d : ℕ) := Fin (d+d)
abbrev W (d : ℕ) := I d → I d → ℂ

def side : I d → Fin 2 := Fin.addCases (fun _ => 1) (fun _ => 0)
def place : I d → Fin d := Fin.addCases id id
def block (d : ℕ) (k : Fin 2) := Finset.univ.filter (fun j : I d => side j = k)
def powers (s : Finset (I d)) : Fin 2 →₀ ℕ := ∑ j ∈ s, Finsupp.single (side j) 1

private theorem dim_block (k : Fin 2) : (block d k).card = d := by
  have hi : Set.InjOn (@place d) (block d k) := by
    intro i hi j hj he
    have hk := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [side,place,Fin.addCases_left,Fin.addCases_right,id_eq] at hk he <;>
      (first | exact congrArg (Fin.castAdd d) he | exact congrArg (Fin.natAdd d) he | omega)
  have hu : (block d k).image place = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    fin_cases k
    · exact Finset.mem_image.mpr ⟨Fin.natAdd d i,
      by simp only [block,Finset.mem_filter,Finset.mem_univ,true_and,side];exact Fin.addCases_right ..,
      by unfold place; exact Fin.addCases_right ..⟩
    exact Finset.mem_image.mpr ⟨Fin.castAdd d i,
      by simp only [block,Finset.mem_filter,Finset.mem_univ,true_and,side];exact Fin.addCases_left ..,
      by unfold place; exact Fin.addCases_left ..⟩
  rw [←Finset.card_image_iff.mpr hi,hu,Finset.card_fin]

private theorem total (s : Finset (I d)) : powers s 0 + powers s 1 = s.card := by
  induction s using Finset.induction with
  | empty => simp [powers]
  | @insert i s hi ih =>
    simp only [powers,Finset.sum_insert hi,Finsupp.add_apply,Finset.card_insert_of_notMem hi]
    unfold powers at ih
    simp only [Finsupp.finsetSum_apply] at ih
    generalize side i = a
    fin_cases a <;> simp only [Finsupp.single_apply] <;> norm_num <;> omega

private theorem pure (s : Finset (I d)) (k : Fin 2) :
    powers s = Finsupp.single k d ↔ s = block d k := by
  constructor
  · intro he
    have hcard : s.card = d := by
      rw [←total,he]
      fin_cases k <;> simp
    apply Finset.eq_of_subset_of_card_le _ (by rw [hcard,dim_block])
    intro i hi
    simp only [block,Finset.mem_filter,Finset.mem_univ,true_and]
    by_contra hne
    have hj : 1 ≤ powers s (side i) := by
      unfold powers
      rw [Finsupp.finsetSum_apply]
      simpa only [Finsupp.single_eq_same] using Finset.single_le_sum
        (f:=fun j : I d => (Finsupp.single (side j) 1 : Fin 2 →₀ ℕ) (side i)) (by intros;omega) hi
    simp [he,hne] at hj
  rintro rfl
  unfold powers
  have hk (i) (hi : i ∈ block d k) : side i = k := (Finset.mem_filter.mp hi).2
  rw [Finset.sum_congr rfl (fun i hi => congrArg (fun j => Finsupp.single j 1) (hk i hi)),Finset.sum_const,dim_block]
  ext j
  simp [Finsupp.single_apply]

def rows (A B : W d) (s : Finset (I d)) : Matrix (I d) (I d) ℂ :=
  Matrix.of (s.piecewise A B)

def equation (A B : W d) : MvPolynomial (Fin 2) ℂ :=
  ∑ s : Finset (I d), monomial (powers s) (rows A B s).det

theorem leading (A B : W d) (k : Fin 2) :
    (equation A B).coeff (Finsupp.single k d) = (rows A B (block d k)).det := by
  simp [equation,coeff_sum,coeff_monomial,pure]

theorem degree (A B : W d) (h : ∀ i j : I d, place i = place j → A i = A j) :
    (equation A B).totalDegree ≤ d := by
  apply totalDegree_finsetSum_le
  intro s _
  by_cases hs : (rows A B s).det = 0
  · simp [hs]
  have hi : Set.InjOn (@place d) s := by
    intro i hi j hj he
    by_contra hn
    apply hs
    apply Matrix.det_zero_of_row_eq hn
    change s.piecewise A B i = s.piecewise A B j
    simpa [Finset.piecewise,show i ∈ s from hi,show j ∈ s from hj] using h i j he
  rw [totalDegree_monomial _ hs,Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two,total,
    ←Finset.card_image_iff.mpr hi]
  simpa using Finset.card_le_univ (s.image place)

private theorem mono (s : Finset (I d)) (v : ℂ) (x : Fin 2 → ℂ) :
    eval x (monomial (powers s) v) = (∏ i ∈ s, x (side i))*v := by
  induction s using Finset.induction with
  | empty => simp [powers]
  | @insert i s hi ih =>
    have he : powers (insert i s) = Finsupp.single (side i) 1 + powers s :=
      Finset.sum_insert hi
    have hh : monomial (powers (insert i s)) v = X (side i) * monomial (powers s) v := by
      rw [he,X,monomial_mul,one_mul]
    rw [hh,map_mul,eval_X,ih,Finset.prod_insert hi,mul_assoc]

theorem evaluate (A B : W d) (x : Fin 2 → ℂ) :
    eval x (equation A B) = (Matrix.of (fun i j => x (side i)*A i j+B i j)).det := by
  let u := fun i : I d => x (side i)
  let p := (Matrix.detRowAlternating : (I d → ℂ) [⋀^I d]→ₗ[ℂ] ℂ).toMultilinearMap
  change eval x (equation A B) = p ((fun i => u i • A i) + B)
  rw [p.map_add_univ,equation,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [mono]
  have he : s.piecewise (fun i => u i • A i) B =
      s.piecewise (fun i => u i • s.piecewise A B i) (s.piecewise A B) := by
    funext i
    by_cases h : i ∈ s <;> simp [Finset.piecewise,h]
  rw [he,p.map_piecewise_smul,smul_eq_mul]
  rfl

private def table (P Q : Polynomial ℂ) (d : ℕ) : W d := fun i j => (P.sylvester Q d d) j i

private theorem table_eq (P Q : Polynomial ℂ) (i j : I d) :
    table P Q d i j = if (j : ℕ) ∈ Set.Icc (place i).val ((place i).val+d)
      then (if side i = 0 then P else Q).coeff (j.val-(place i).val) else 0 := by
  induction i using Fin.addCases <;> simp only [table,Polynomial.sylvester,Matrix.of_apply,side,place,Fin.addCases_left,Fin.addCases_right,id_eq] <;> simp

private theorem table_det (P Q : Polynomial ℂ) :
    (Matrix.of (table P Q d)).det = P.resultant Q d d := Matrix.det_transpose _

def relation (P Q T : Polynomial ℂ) (d : ℕ) :=
  equation (table T T d) (table P Q d)

theorem relation_degree (P Q T : Polynomial ℂ) (d : ℕ) :
    (relation P Q T d).totalDegree ≤ d := by
  apply degree
  intro i j he
  funext z
  simp only [table_eq,ite_self,he]

theorem relation_extreme (P Q T : Polynomial ℂ) (d : ℕ) (k : Fin 2) :
    (relation P Q T d).coeff (Finsupp.single k d) =
      (if k=0 then T else P).resultant (if k=1 then T else Q) d d := by
  rw [relation,leading,←table_det]
  apply congrArg Matrix.det
  ext i j
  unfold rows
  simp only [Matrix.of_apply,Finset.piecewise,block,Finset.mem_filter,Finset.mem_univ,true_and]
  simp only [ite_apply,table_eq]
  generalize side i = b
  fin_cases b <;> fin_cases k <;> simp

theorem relation_eval (P Q T : Polynomial ℂ) (d : ℕ) (x y : ℂ) :
    eval ![x,y] (relation P Q T d) =
      (Polynomial.C x * T + P).resultant (Polynomial.C y * T + Q) d d := by
  rw [relation,evaluate,←table_det]
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.of_apply,table_eq,ite_self]
  generalize side i = k
  fin_cases k <;> simp [Polynomial.coeff_add,Polynomial.coeff_C_mul] <;> split_ifs <;> simp

end
end ZilberPink.IncidenceCount.PencilForm

/-!
# A plane equation for rational functions with a common pole divisor

Use the Sylvester determinant of the two degree-d pencils. Its
degree-d terms on the two axes are nonzero by coprimality. A
generic diagonal specialization has neither a common finite
root nor a common root at infinity.
-/

namespace ZilberPink.IncidenceCount.PencilForm

open Polynomial Set
noncomputable section

variable {P Q T : Polynomial ℂ} {d : ℕ}

private theorem padded (hd : 0 < d) (h : max P.natDegree Q.natDegree = d) :
    P.resultant Q d d = 0 ↔ ∃ x, P.eval x = 0 ∧ Q.eval x = 0 := by
  rcases le_total Q.natDegree P.natDegree with h'|h'
  · rw [max_eq_left h'] at h
    subst d
    exact CycloSpecialization.common_root (ne_zero_of_natDegree_gt hd) h'
  rw [max_eq_right h'] at h
  subst d
  rw [resultant_comm,mul_eq_zero,or_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),
    CycloSpecialization.common_root (ne_zero_of_natDegree_gt hd) h']
  exact exists_congr fun _ => and_comm

private theorem no_root (hp : IsCoprime P Q) {t : ℂ} (h : P.eval t = 0) : Q.eval t ≠ 0 := by
  intro h'
  obtain ⟨a,b,he⟩ := hp
  have hv := congrArg (eval t) he
  simp [h,h'] at hv

private theorem padded_ne (hd : 0 < d) (h : max P.natDegree Q.natDegree = d)
    (hc : IsCoprime P Q) : P.resultant Q d d ≠ 0 := by
  intro he
  obtain ⟨t,h₁,h₂⟩ := (padded hd h).mp he
  exact no_root hc h₁ h₂

private def pencil (P T : Polynomial ℂ) (v : ℂ) := C v * (-T) + P

private theorem degree_le (P T : Polynomial ℂ) (v : ℂ) :
    (pencil P T v).natDegree ≤ max P.natDegree T.natDegree := by
  unfold pencil
  exact (natDegree_add_le ..).trans (max_le
    ((natDegree_C_mul_le ..).trans (by rw [natDegree_neg];exact le_max_right ..)) (le_max_left ..))

private theorem value (P T : Polynomial ℂ) (v t : ℂ) :
    (pencil P T v).eval t = P.eval t - v*T.eval t := by
  rw [pencil,eval_add,eval_mul,eval_C,eval_neg];ring

private theorem full_degree (hd : 0 < d) (hp : max P.natDegree T.natDegree = d)
    {v : ℂ} (hv : v ≠ P.coeff d/T.coeff d) : (pencil P T v).natDegree = d := by
  apply le_antisymm ((degree_le ..).trans_eq hp)
  apply le_natDegree_of_ne_zero
  intro h
  rw [pencil,coeff_add,coeff_C_mul,coeff_neg] at h
  by_cases hT : T.coeff d = 0
  · have hP : P.coeff d = 0 := by simpa only [hT,neg_zero,mul_zero,zero_add] using h
    have hh (R : Polynomial ℂ) (he : R.coeff d = 0) (hk : R.natDegree = d) : False := by
      have hn := ne_zero_of_natDegree_gt (hk.symm ▸ hd)
      exact leadingCoeff_ne_zero.mpr hn (by rwa [←hk] at he)
    rcases le_total P.natDegree T.natDegree with h|h
    · exact hh T hT ((max_eq_right h).symm.trans hp)
    exact hh P hP ((max_eq_left h).symm.trans hp)
  apply hv
  rw [eq_div_iff hT]
  linear_combination -h

private theorem diagonal (hd : 0 < d) (hp : max P.natDegree T.natDegree = d)
    (hq : max Q.natDegree T.natDegree = d) (hc : IsCoprime P T) (hne : P ≠ Q) :
    ∃ v : ℂ, (pencil P T v).resultant (pencil Q T v) d d ≠ 0 := by
  let f := fun t => P.eval t/T.eval t
  obtain ⟨v,hv⟩ := (((finite_setOf_isRoot (sub_ne_zero.mpr hne)).image f).insert
    (P.coeff d/T.coeff d)).exists_notMem
  have hd' := full_degree hd hp (fun h => hv (mem_insert_iff.mpr (Or.inl h)))
  refine ⟨v,fun he => ?_⟩
  have hm : max (pencil P T v).natDegree (pencil Q T v).natDegree = d := by
    rw [hd',max_eq_left ((degree_le ..).trans_eq hq)]
  obtain ⟨t,h₁,h₂⟩ := (padded hd hm).mp he
  rw [value,sub_eq_zero] at h₁ h₂
  have ht : T.eval t ≠ 0 := fun h => no_root hc (by rw [h₁,h,mul_zero]) h
  apply hv
  refine mem_insert_of_mem _ ⟨t,?_,(div_eq_iff ht).mpr h₁⟩
  change (P-Q).eval t = 0
  rw [eval_sub,h₁,h₂,sub_self]

private theorem padded_zero (hd : 0 < d) (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    {t : ℂ} (hs : P.eval t = 0) (ht : Q.eval t = 0) : P.resultant Q d d = 0 := by
  rcases (max_le hp hq).eq_or_lt with he|he
  · exact (padded hd he).mpr ⟨t,hs,ht⟩
  exact resultant_eq_zero_of_lt_lt _ _ _ _ (lt_of_le_of_lt (le_max_left ..) he)
    (lt_of_le_of_lt (le_max_right ..) he)

theorem common_poles (P Q T : Polynomial ℂ) (hd : 0 < d) (hp : max P.natDegree T.natDegree = d)
    (hq : max Q.natDegree T.natDegree = d) (hp' : IsCoprime P T) (hq' : IsCoprime Q T) (hne : P ≠ Q) :
    ∃ F : MvPolynomial (Fin 2) ℂ, F.totalDegree ≤ d ∧ F.coeff (Finsupp.single 0 d) ≠ 0 ∧
      F.coeff (Finsupp.single 1 d) ≠ 0 ∧ (∃ v : ℂ, MvPolynomial.eval ![v,v] F ≠ 0) ∧
      ∀ t : ℂ, T.eval t ≠ 0 → MvPolynomial.eval ![P.eval t/T.eval t,Q.eval t/T.eval t] F = 0 := by
  refine ⟨relation P Q (-T) d,relation_degree ..,?_,?_,?_,?_⟩
  · rw [relation_extreme,if_pos rfl,if_neg (by decide : (0:Fin 2) ≠ 1)]
    exact padded_ne hd (by rw [natDegree_neg,max_comm,hq]) ((IsCoprime.neg_right_iff ..).mpr hq').symm
  · rw [relation_extreme,if_neg (by decide : (1:Fin 2) ≠ 0),if_pos rfl]
    exact padded_ne hd (by rw [natDegree_neg,hp]) ((IsCoprime.neg_right_iff ..).mpr hp')
  · obtain ⟨v,hv⟩ := diagonal hd hp hq hp' hne
    exact ⟨v,by rw [relation_eval];exact hv⟩
  intro t ht
  rw [relation_eval]
  have he (A : Polynomial ℂ) : (pencil A T (A.eval t/T.eval t)).eval t = 0 := by
    rw [value,div_mul_cancel₀ _ ht,sub_self]
  exact padded_zero hd ((degree_le ..).trans_eq hp) ((degree_le ..).trans_eq hq) (he P) (he Q)

end
end ZilberPink.IncidenceCount.PencilForm
