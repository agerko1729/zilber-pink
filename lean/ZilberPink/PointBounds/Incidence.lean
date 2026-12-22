import Mathlib.Topology.Algebra.MvPolynomial
import ZilberPink.CommonPole.Rank
import ZilberPink.PeriodRationalCandidates
import ZilberPink.PeriodRationalProjection
import ZilberPink.PointBounds.FieldDirections

/-!
# Equations of uniformly bounded degree on meagre fibers

Project a constructible condition, with its parameters left
as variables. In a meagre fiber every nonempty basic piece
has a nonzero equation. Multiply one equation per piece.
-/

namespace ZilberPink.AffineTest

open MvPolynomial Set
noncomputable section
variable {I J : Type}

private def specialize (x : I → ℂ) (q : Poly (I ⊕ J)) : Poly J :=
  aeval (Sum.elim (C ∘ x) X) q

private theorem evaluate_specialize (x : I → ℂ) (y : J → ℂ) (q : Poly (I ⊕ J)) :
    eval y (specialize x q) = eval (Sum.elim x y) q := by
  change aeval y (aeval (Sum.elim (C ∘ x) X) q) = aeval (Sum.elim x y) q
  rw [comp_aeval_apply]
  congr 2
  ext i
  cases i <;> simp

private theorem degree_specialize (x : I → ℂ) (q : Poly (I ⊕ J)) :
    (specialize x q).totalDegree ≤ q.totalDegree := by
  classical
  unfold specialize
  conv_lhs => rw [q.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial]
  refine (totalDegree_mul ..).trans ?_
  rw [algebraMap_eq,totalDegree_C,zero_add,Finsupp.prod]
  refine (totalDegree_finsetProd ..).trans ((Finset.sum_le_sum ?_).trans (le_totalDegree hm))
  intro i _
  apply (totalDegree_pow ..).trans
  cases i <;> simp

/-- The degree bound is uniform in all values of the base parameters. -/
theorem Test.meagre_fiber [Fintype J] {S : Set (I ⊕ J → ℂ)} (hs : Test S) :
    ∃ D : ℕ, ∀ x, IsMeagre {y | Sum.elim x y ∈ S} →
      ∃ q : Poly J, q ≠ 0 ∧ q.totalDegree ≤ D ∧ ∀ y, Sum.elim x y ∈ S → eval y q = 0 := by
  classical
  obtain ⟨F,hF⟩ := hs.basic
  let D (c : F) := ∑ i, (c.val.g i).totalDegree
  refine ⟨∑ c, D c,fun x hy => ?_⟩
  have he (c : F) : ∃ q : Poly J, q ≠ 0 ∧ q.totalDegree ≤ D c ∧
      ∀ y, (∀ i, eval (Sum.elim x y) (c.val.g i) = 0) → eval (Sum.elim x y) c.val.f ≠ 0 → eval y q = 0 := by
    by_cases hz : ∃ i, specialize x (c.val.g i) ≠ 0
    · obtain ⟨i,hi⟩ := hz
      refine ⟨_,hi,(degree_specialize ..).trans ?_,fun y h _ => (evaluate_specialize ..).trans (h i)⟩
      exact Finset.single_le_sum (f:=fun i => (c.val.g i).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    push Not at hz
    refine ⟨1,one_ne_zero,by simp,fun y _ hn => ?_⟩
    let q := specialize x c.val.f
    let U := {t | eval t q ≠ 0}
    have ho : IsOpen U := isOpen_ne_fun (MvPolynomial.continuous_eval q) continuous_const
    have hh : U.Nonempty := ⟨y,fun h => hn ((evaluate_specialize ..).symm.trans h)⟩
    exfalso
    apply not_isMeagre_of_isOpen ho hh
    apply hy.mono
    intro t ht
    apply (hF _).mpr
    refine ⟨c,c.property,fun i => ?_,fun h => ht ((evaluate_specialize ..).trans h)⟩
    rw [←evaluate_specialize,hz,map_zero]
  choose q hn hb he using he
  refine ⟨∏ c, q c,Finset.prod_ne_zero_iff.mpr (fun c _ => hn c),
    (totalDegree_finsetProd ..).trans (Finset.sum_le_sum fun c _ => hb c),?_⟩
  intro y ha
  obtain ⟨c,hc,hh,hg⟩ := (hF _).mp ha
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨c,hc⟩ : F)) (he ⟨c,hc⟩ y hh hg)

end
end ZilberPink.AffineTest

/-!
# Relative rank and uniform equations for incidence samples

If the base satisfies relations of bounded degree on every
set of more than d coordinates and at most p fiber coordinates
move freely over the base, the joint sample satisfies relations
of bounded degree on every set of more than d+p coordinates.
Constructibility is used with the coefficients as parameters.
-/

namespace ZilberPink.IncidenceCount

open ArithmeticDerivation AffineTest Module MvPolynomial Set
noncomputable section
variable {h a : ℕ} {I : Type}

/-- At most p coordinates can move with the witness and finitely
many chart constants held fixed. -/
structure Family (h a p : ℕ) where
  locus : Set (Fin (h+a) → ℂ)
  test : Test locus
  constants : Finset ℂ
  bound : ∀ w x, Fin.append w x ∈ locus →
    finrank ℂ (directions (constants ∪ Set.range w) x) ≤ p

private theorem uniform_projection [Fintype I] {S : Set (I ⊕ Fin h → ℂ)}
    (hs : Test S) (J : Finset (Fin h)) :
    ∃ b : ℕ, ∀ (t : I → ℂ) (A : Set ℂ), A.Finite →
      (∀ y, Sum.elim t y ∈ S → finrank ℂ (directions A y) < J.card) →
      ∃ q : Poly (Fin h), q ≠ 0 ∧ q.totalDegree ≤ b ∧ q.vars ⊆ J ∧
        ∀ y, Sum.elim t y ∈ S → eval y q = 0 := by
  classical
  let j : J → Fin h := Subtype.val
  let m : I ⊕ J → I ⊕ Fin h := Sum.map id j
  obtain ⟨b,hb⟩ := (hs.project m).meagre_fiber
  refine ⟨b,fun t A hA hr => ?_⟩
  have hm : IsMeagre {u : J → ℂ | ∃ y ∈ S, y ∘ m = Sum.elim t u} := by
    apply (meagre_deficient (I:=J) A hA).mono
    rintro u ⟨y,hy,he⟩ hu
    let z := y ∘ Sum.inr
    have hz : Sum.elim t z = y := by
      funext i
      cases i with
      | inl i => exact (congrFun he (.inl i)).symm
      | inr i => rfl
    have he' : z ∘ j = u := funext fun i => congrFun he (Sum.inr i)
    have hh := Submodule.finrank_map_le (selectCoords j) (directions A z)
    rw [←directions_pull,he',hu,finrank_top,finrank_pi,Fintype.card_coe] at hh
    exact (hr z (hz.symm ▸ hy)).not_ge hh
  obtain ⟨q,hq,hd,he⟩ := hb t hm
  refine ⟨rename j q,fun h => hq (rename_injective j Subtype.val_injective (h.trans (map_zero _).symm)),
    (totalDegree_rename_le ..).trans hd,?_,fun y hy => ?_⟩
  · intro i hi
    obtain ⟨k,_,rfl⟩ := mem_vars_rename _ _ hi
    exact k.property
  rw [eval_rename]
  exact he (y ∘ j) ⟨Sum.elim t y,hy,funext fun i => by cases i <;> rfl⟩

private theorem base_bound (w : Fin h → ℂ) (A : Set ℂ) (d : ℕ)
    (hr : ∀ J : Finset (Fin h), d < J.card → ∃ p : Poly (Fin h),
      p ≠ 0 ∧ p.vars ⊆ J ∧ (p.coeffs : Set ℂ) ⊆ A ∧ eval w p = 0) :
    finrank ℂ (directions A w) ≤ d := by
  classical
  obtain ⟨J,hJ,hd⟩ := exists_coordinates A w
  refine hd.trans (le_of_not_gt fun hd' => ?_)
  obtain ⟨p,hp,hv,hc,he⟩ := hr J hd'
  let j : J → Fin h := Subtype.val
  obtain ⟨q,hq⟩ : ∃ q : Poly J, rename j q = p :=
    exists_rename_eq_of_vars_subset_range p j Subtype.val_injective (fun i hi => ⟨⟨i,hv hi⟩,rfl⟩)
  have hk (δ : ArithmeticDerivation) (hδ : δ ∈ fixing A) (e : J →₀ ℕ) : δ (q.coeff e) = 0 := by
    rw [←coeff_rename_mapDomain j Subtype.val_injective q e,hq]
    by_cases hz : p.coeff (Finsupp.mapDomain j e) = 0
    · rw [hz,map_zero]
    exact hδ _ (hc (Finset.mem_image.mpr ⟨_,mem_support_iff.mpr hz,rfl⟩))
  rw [←hq,eval_rename] at he
  exact hp (by rw [←hq,independent_of_directions hJ q hk he,map_zero])

private abbrev PM (h b : ℕ) := ↥(restrictTotalDegree (Fin h) ℂ b)
private abbrev Key (h b : ℕ) := Finset (Fin h) × Fin (finrank ℂ (PM h b))

private def equation (b : ℕ) (t : Key h b → ℂ) (J : Finset (Fin h)) : Poly (Fin h) :=
  ∑ i, C (t (J,i)) * ((finBasis ℂ (PM h b)) i).val

private theorem represent (b : ℕ) (P : Finset (Fin h) → PM h b) :
    ∃ t, ∀ K, equation b t K = (P K).val := by
  classical
  let e := finBasis ℂ (PM h b)
  refine ⟨fun k => e.repr (P k.1) k.2,fun K => ?_⟩
  simpa only [equation,Submodule.coe_sum,Submodule.coe_smul,smul_eq_C_mul,e] using congrArg Subtype.val (e.sum_repr (P K))

private def cut {p : ℕ} (F : Family h a p) (b : ℕ) : Set (Key h b ⊕ Fin (h+a) → ℂ) :=
  {y | y ∘ Sum.inr ∈ F.locus ∧ ∀ K, eval (y ∘ Sum.inr ∘ Fin.castAdd a) (equation b (y ∘ Sum.inl) K) = 0}

private theorem cut_test {p : ℕ} (F : Family h a p) (b : ℕ) : Test (cut F b) := by
  let J := Key h b ⊕ Fin (h+a)
  unfold cut
  refine Test.inter (F.test.preimage (f:=fun y : J → ℂ => y ∘ Sum.inr) (fun i => Expression.proj (Sum.inr i))) ?_
  apply Test.forall'
  intro K
  apply Test.eq _ (Expression.const _)
  simp only [equation,map_sum,map_mul,eval_C,Function.comp_apply]
  apply Expression.sum
  intro i
  exact (Expression.proj (Sum.inl (K,i) : J)).mul
    (Expression.polynomial (fun j => Expression.proj (Sum.inr (Fin.castAdd a j) : J)) _)

/-- The bound may depend on the whole incident family and on the old
degree bound. It is independent of the sample and its cardinality. -/
theorem Family.joint_degree {p : ℕ} (F : Family h a p) (b : ℕ) :
    ∃ B : ℕ, ∀ (U : Type) (w : U → Fin h → ℂ) (x : U → Fin a → ℂ) (d : ℕ),
      (∀ i, Fin.append (w i) (x i) ∈ F.locus) →
      (∀ J : Finset (Fin h), d < J.card → Dependent w b J) →
      ∀ J : Finset (Fin (h+a)), d+p < J.card → Dependent (fun i => Fin.append (w i) (x i)) B J := by
  classical
  choose D hD using uniform_projection (cut_test F b)
  refine ⟨∑ J, D J,fun U w x d hi hr J hJ => ?_⟩
  have he (K : Finset (Fin h)) : ∃ q : PM h b, (d < K.card → q.val ≠ 0 ∧ q.val.vars ⊆ K) ∧
      ∀ i, eval (w i) q.val = 0 := by
    by_cases hK : d < K.card
    · obtain ⟨q,hq,hd,hv,hz⟩ := hr K hK
      exact ⟨⟨q,(mem_restrictTotalDegree ..).mpr hd⟩,fun _ => ⟨hq,hv⟩,hz⟩
    exact ⟨0,fun h => (hK h).elim,by simp⟩
  choose P hP hz using he
  obtain ⟨t,ht⟩ := represent b P
  let A := F.constants ∪ Finset.univ.biUnion (fun K => (P K).val.coeffs)
  have hA : (F.constants : Set ℂ) ⊆ A := Finset.subset_union_left
  have hc (K) : ((P K).val.coeffs : Set ℂ) ⊆ A := fun _ he =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K,Finset.mem_univ _,he⟩)
  have hd (y : Fin (h+a) → ℂ) (hy : Sum.elim t y ∈ cut F b) :
      finrank ℂ (directions A y) < J.card := by
    let v := y ∘ Fin.castAdd a
    let z := y ∘ Fin.natAdd h
    have hy' : Fin.append v z = y := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [v,z]
    have hv : finrank ℂ (directions A v) ≤ d := by
      apply base_bound
      intro K hK
      refine ⟨_,(hP K hK).1,(hP K hK).2,hc K,?_⟩
      rw [←ht]
      exact hy.2 K
    have hu : finrank ℂ (directions ((A : Set ℂ) ∪ Set.range v) z) ≤ p :=
      (Submodule.finrank_mono (directions_anti (Set.union_subset_union_left _ hA) z)).trans
        (F.bound v z (hy'.symm ▸ hy.1))
    rw [←hy']
    exact ((append_bound _ v z).trans (Nat.add_le_add hv hu)).trans_lt hJ
  obtain ⟨q,hq,hb,hv,hz'⟩ := hD J t A A.finite_toSet hd
  refine ⟨q,hq,hb.trans (Finset.single_le_sum (f:=D) (fun _ _ => Nat.zero_le _) (Finset.mem_univ J)),hv,
    fun i => hz' _ ⟨hi i,fun K => ?_⟩⟩
  change eval (Fin.append (w i) (x i) ∘ Fin.castAdd a) (equation b t K) = 0
  rw [ht,show Fin.append (w i) (x i) ∘ Fin.castAdd a = w i from funext fun j => Fin.append_left ..]
  exact hz K i

end
end ZilberPink.IncidenceCount

/-!
# Auxiliary relations from the joint rank bound

Count monomial columns in both the integer witnesses and the
analytic coordinates. A two-dimensional loss pays for Taylor
approximation in one complex variable.
-/

namespace ZilberPink.IncidenceCount

open MvPolynomial Module
noncomputable section
variable {h a L : ℕ} {I U : Type}

private def joint (M : MvPolynomial (Fin h) ℂ) (e : Box a L) : MvPolynomial (Fin (h+a)) ℂ :=
  rename (Fin.castAdd a) M * ∏ j, X (Fin.natAdd h j) ^ (e j).val

private theorem degree_joint (M : MvPolynomial (Fin h) ℂ) (e : Box a L) :
    (joint M e).totalDegree ≤ M.totalDegree + a*L := by
  refine (totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_rename_le ..) ?_)
  calc
    _ ≤ ∑ i, (e i).val := by
      simpa using totalDegree_finsetProd Finset.univ (fun i => (X (Fin.natAdd h i) : MvPolynomial _ ℂ) ^ (e i).val)
    _ ≤ ∑ _ : Fin a, L := Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (e i).isLt
    _ = _ := by simp

private theorem joint_relation [Fintype I] [Fintype U] (w : I → Fin h → ℂ) (x : I → Fin a → ℂ)
    (M : U → MvPolynomial (Fin h) ℂ) (hM : ∀ j, (M j).totalDegree ≤ h*L)
    (hc : finrank ℂ (space (fun i => Fin.append (w i) (x i)) ((h+a)*L)) < Fintype.card U*(L+1)^a) :
    ∃ c : U → Box a L → ℂ, (∃ j, c j ≠ 0) ∧
      ∀ i, ∑ j, (∑ e, c j e * mon (x i) e) * eval (w i) (M j) = 0 := by
  classical
  let v i := Fin.append (w i) (x i)
  let V := space v ((h+a)*L)
  let Y (u : U × Box a L) (i) := mon (x i) u.2 * eval (w i) (M u.1)
  have he (u) : Y u ∈ V := by
    refine ⟨joint (M u.1) u.2,(mem_restrictTotalDegree ..).mpr ?_,?_⟩
    · rw [Nat.add_mul]
      exact (degree_joint ..).trans (Nat.add_le_add_right (hM _) _)
    funext i
    change aeval (fun j i => v i j) _ i = _
    rw [eval_sample]
    simp [Y,v,joint,mon,eval_rename,Function.comp_def,mul_comm]
  let f : U × Box a L → V := fun j => ⟨Y j,he j⟩
  have hn : ¬ LinearIndependent ℂ f := fun h => hc.not_ge (by simpa [Box] using h.fintype_card_le_finrank)
  obtain ⟨c,hh,⟨j,e⟩,he⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨fun j e => c (j,e),⟨j,fun hz => he (congrFun hz e)⟩,fun i => ?_⟩
  have hz := congrArg (fun v : V => v.val i) hh
  simpa [f,Y,Fintype.sum_prod_type,Finset.sum_apply,Finset.sum_mul,mul_assoc] using hz

private theorem degree_budget (h p b k d : ℕ) (hd : d ≤ h) :
    ∃ L T : ℕ, 2*(T*(4*(k*(h*L))+1)) ≤ (L+1)^d ∧
      2^(h+(p+2))*(b+1)^(h+(p+2))*((h+(p+2))*L+1)^(d+p) < (T+1)*(L+1)^(p+2) := by
  let q := h+(p+2)
  let A := 2^q*(b+1)^q*(q+1)^q
  let K := 4*k*h+1
  let L := 2*A*K+1
  let n := 4*(k*(h*L))+1
  let m := (L+1)^d
  let T := m/(2*n)
  have hn : 0 < n := by unfold n;omega
  refine ⟨L,T,?_,?_⟩
  · change 2*(T*n) ≤ m
    rw [mul_left_comm]
    exact Nat.div_mul_le_self ..
  have hu : m ≤ (T+1)*(2*n) :=
    ((Nat.div_lt_iff_lt_mul (by omega : 0 < 2*n)).mp (Nat.lt_succ_self _)).le
  have hkn : n ≤ K*(L+1) := by
    change 4*(k*(h*L))+1 ≤ (4*k*h+1)*(L+1)
    nlinarith [Nat.zero_le (k*h)]
  have hv : (q*L+1)^(d+p) ≤ (q+1)^q*(m*(L+1)^p) := by
    calc
      _ ≤ ((q+1)*(L+1))^(d+p) := Nat.pow_le_pow_left (by nlinarith) _
      _ = (q+1)^(d+p)*(m*(L+1)^p) := by rw [mul_pow,pow_add (L+1)]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by unfold q;omega))
  calc
    _ ≤ 2^q*(b+1)^q*((q+1)^q*(m*(L+1)^p)) := Nat.mul_le_mul_left _ hv
    _ = A*(L+1)^p*m := by unfold A;ring
    _ ≤ A*(L+1)^p*((T+1)*(2*(K*(L+1)))) := by
      gcongr
      exact hu.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hkn))
    _ = (T+1)*(L+1)^p*(L+1)*(2*A*K) := by ring
    _ < (T+1)*(L+1)^p*(L+1)*(L+1) := Nat.mul_lt_mul_of_pos_left (by unfold L;omega) (by positivity)
    _ = _ := by rw [pow_add];ring

/-- All column subsets larger than a common threshold satisfy a
relation. The threshold is small enough for the analytic determinant. -/
theorem Family.relations {p : ℕ} (F : Family h (p+2) p) (b k : ℕ) (J : Finset (Fin h)) :
    ∃ L T, 2*(T*(4*(k*(h*L))+1)) ≤ Fintype.card (Column J L) ∧
      ∀ (I : Type) [Fintype I] (w : I → Fin h → ℤ) (x : I → Fin (p+2) → ℂ),
        (∀ i, Fin.append (fun j => (w i j : ℂ)) (x i) ∈ F.locus) →
        (∀ K : Finset (Fin h), J.card < K.card → Dependent (fun i j => (w i j : ℂ)) b K) →
        ∀ (U : Type) [Fintype U] (f : U → Column J L), T < Fintype.card U →
          ∃ c : U → Box (p+2) L → ℂ, (∃ j, c j ≠ 0) ∧
            ∀ i, ∑ j, (∑ e, c j e * mon (x i) e) * (values w (f j) i : ℂ) = 0 := by
  classical
  obtain ⟨B,hB⟩ := F.joint_degree b
  obtain ⟨L,T,ht,hc⟩ := degree_budget h p B k J.card (by simpa using Finset.card_le_univ J)
  refine ⟨L,T,by rwa [column_card],?_⟩
  intro I _ w x hi hd U _ f hs
  let v := fun i j => (w i j : ℂ)
  have hr := space_bound (fun i => Fin.append (v i) (x i)) ((h+(p+2))*L) (hB I v x J.card hi hd)
  obtain ⟨c,he,hz⟩ := joint_relation v x (fun j => column (f j)) (fun j => column_degree (f j))
    ((hr.trans_lt hc).trans_le (Nat.mul_le_mul_right _ hs))
  exact ⟨c,he,by simpa only [v,eval_column] using hz⟩

end
end ZilberPink.IncidenceCount
