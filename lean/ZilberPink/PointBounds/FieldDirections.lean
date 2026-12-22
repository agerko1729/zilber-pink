import ZilberPink.CoefficientMotionTangent
import ZilberPink.HeightPartial
import ZilberPink.StrataTubeConjugate

/-!
# Field derivations in affine coordinates

After finitely many complex parameters are held fixed, the directions
of abstract field derivations span the full coordinate space off a
meagre set. A polynomial relation over the fixed parameters prevents
full rank, even at a multiple zero.
-/

namespace ZilberPink.ArithmeticDerivation

open MvPolynomial Coordinates Specialization Set Module
open scoped Topology
noncomputable section

variable {I J : Type}

/-- Derivations fixing each member of the parameter set. -/
def fixing (A : Set ℂ) : Submodule ℂ ArithmeticDerivation where
  carrier := {δ | ∀ z ∈ A, δ z = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {d e} hd he z hz => by change d z + e z = 0;rw [hd z hz,he z hz,add_zero]
  smul_mem' := fun c d hd z hz => by change c * d z = 0;rw [hd z hz,mul_zero]

def evaluateAt (x : I → ℂ) : ArithmeticDerivation →ₗ[ℂ] (I → ℂ) where
  toFun δ := δ ∘ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def directions (A : Set ℂ) (x : I → ℂ) := (fixing A).map (evaluateAt x)

theorem directions_anti {A B : Set ℂ} (h : A ⊆ B) (x : I → ℂ) :
    directions B x ≤ directions A x :=
  Submodule.map_mono (fun _ he z hz => he z (h hz))

variable [Fintype I]

private theorem meagre_zero {f : (I → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f univ)
    (hne : ∃ x, f x ≠ 0) : IsMeagre {y | f y = 0} := by
  apply IsNowhereDense.isMeagre
  rw [IsNowhereDense,(isClosed_eq (continuous_iff_continuousAt.mpr (fun x =>
    (hf x (mem_univ _)).continuousAt)) continuous_const).closure_eq]
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨x,hx⟩ := hne
  exact hx (hf.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const
    isPreconnected_univ (mem_univ y) (mem_interior_iff_mem_nhds.mp hy) (mem_univ x))

/-- Include the parameters among the coordinates of an arithmetic
tangent space. At a generic point every vertical direction belongs to it. -/
theorem meagre_deficient (A : Set ℂ) (hA : A.Finite) :
    IsMeagre {x : I → ℂ | directions A x ≠ ⊤} := by
  classical
  letI := hA.fintype
  let n := Fintype.card (A ⊕ I)
  let e := Fintype.equivFin (A ⊕ I)
  let a : Vec n := Sum.elim Subtype.val (fun _ => 0) ∘ e.symm
  let L : (I → ℂ) →L[ℂ] Vec n := ContinuousLinearMap.pi fun j =>
    Sum.elim (fun _ : A => 0) (fun i => ContinuousLinearMap.proj i) (e.symm j)
  let T := fun x => a + L x
  have ht (x) : HasFDerivAt T L x := L.hasFDerivAt.const_add _
  let K := algebraicClosure ℚ ℂ
  let P := MvPolynomial (Fin n) K
  haveI : Countable P := GaugeDescent.countable_equations
  let F (p : P) (x) := eval (T x) (MvPolynomial.map (algebraMap K ℂ) p)
  have ha (p : P) : AnalyticOnNhd ℂ (F p) univ := fun x _ =>
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (analyticAt_const.add (L.analyticAt x))) _
  let Q := {p : P // ∃ x, F p x ≠ 0}
  apply (isMeagre_iUnion (fun q : Q => meagre_zero (ha q.val) q.property)).mono
  intro x hx
  by_contra hn
  apply hx
  apply top_unique
  intro v _
  have hm : L v ∈ relationTangent (T x) := by
    apply (mem_relationTangent _ _).mpr
    intro q hq he
    obtain ⟨p,rfl⟩ := Chow.exists_algebraic_lift hq
    have hz : F p = 0 := by
      funext y
      by_contra h
      exact hn (mem_iUnion_of_mem (⟨p,y,h⟩ : Q) he)
    let g := fun w => eval w (MvPolynomial.map (algebraMap K ℂ) p)
    have hd : DifferentiableAt ℂ g (T x) :=
      (AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _).differentiableAt
    have hh := (hd.hasFDerivAt.comp x (ht x)).fderiv
    change fderiv ℂ (F p) x = _ at hh
    rw [hz,fderiv_zero] at hh
    exact (DFunLike.congr_fun hh v).symm
  rw [←range_evaluate] at hm
  obtain ⟨δ,hδ⟩ := hm
  have he (j : A ⊕ I) : δ (T x (e j)) = L v (e j) := congrFun hδ (e j)
  refine ⟨δ,fun z hz => ?_,funext fun i => ?_⟩
  · simpa [T,L,a] using he (.inl ⟨z,hz⟩)
  change δ (x i) = v i
  simpa [T,L,a] using he (.inr i)

omit [Fintype I] in
private theorem partial_eval [DecidableEq I] (x : I → ℂ) (δ : ArithmeticDerivation) (i : I)
    (hi : ∀ j, δ (x j) = if j = i then 1 else 0) (p : MvPolynomial I ℂ)
    (hc : ∀ e, δ (p.coeff e) = 0) : δ (eval x p) = eval x (pderiv i p) := by
  classical
  let E (q : MvPolynomial I ℂ) := δ (eval x q) = eval x (pderiv i q)
  have hm (a b : MvPolynomial I ℂ) (ha : E a) (hb : E b) : E (a*b) := by
    unfold E at *
    simp only [map_mul,δ.leibniz,(pderiv i).leibniz,smul_eq_mul,map_add,ha,hb]
  have hX (j : I) : E (X j) := by
    by_cases he : j = i
    · simp [E,hi,he]
    simp [E,hi,he]
  have hp (j : I) (n : ℕ) : E (X j ^ n) := by
    induction n with
    | zero => simp [E]
    | succ n hn => rw [pow_succ];exact hm _ _ hn (hX j)
  have ht (e : I →₀ ℕ) (s : Finset I) : E (∏ j ∈ s, X j ^ e j) := by
    induction s using Finset.induction_on with
    | empty => simp [E]
    | @insert j s hj hs => rw [Finset.prod_insert hj];exact hm _ _ (hp ..) hs
  rw [p.as_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [monomial_eq]
  exact hm _ _ (by simp [E,hc]) (ht e _)

omit [Fintype I] in
private theorem degree_drop {p : MvPolynomial I ℂ} (h : p.totalDegree ≠ 0) (i : I) :
    (pderiv i p).totalDegree < p.totalDegree := by
  apply lt_of_le_of_lt (b := p.totalDegree - 1) _ (by omega)
  apply Finset.sup_le
  intro e he
  have hc := mem_support_iff.mp he
  rw [Precision.coeff_pderiv] at hc
  have hd := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hc))
  change (e + Finsupp.single i 1).degree ≤ p.totalDegree at hd
  rw [map_add,Finsupp.degree_single] at hd
  change e.degree ≤ p.totalDegree - 1
  omega

omit [Fintype I] in
theorem independent_of_directions {A : Set ℂ} {x : I → ℂ} (hf : directions A x = ⊤)
    (p : MvPolynomial I ℂ) (hc : ∀ δ ∈ fixing A, ∀ e, δ (p.coeff e) = 0)
    (hp : eval x p = 0) : p = 0 := by
  classical
  generalize hn : p.totalDegree = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have hC : p = C (p.coeff 0) := by
      by_cases hz : p.totalDegree = 0
      · exact totalDegree_eq_zero_iff_eq_C.mp hz
      have hd (i : I) : pderiv i p = 0 := by
        have he : (fun j => if j = i then 1 else 0) ∈ directions A x := by rw [hf];trivial
        obtain ⟨δ,hδ,hd⟩ := he
        apply ih _ ((degree_drop hz i).trans_eq hn) (pderiv i p) _ _ rfl
        · intro η hη e
          rw [Precision.coeff_pderiv,η.leibniz,hc η hη]
          simp
        rw [←partial_eval x δ i (fun j => congrFun hd j) p (hc δ hδ),hp,map_zero]
      ext e
      by_cases he : e = 0
      · simp [he]
      obtain ⟨i,hi⟩ : ∃ i, e i ≠ 0 := by
        by_contra! h
        exact he (Finsupp.ext h)
      have hh := congrArg (coeff (e - Finsupp.single i 1)) (hd i)
      rw [Precision.coeff_pderiv,Finsupp.sub_add_single_one_cancel hi,coeff_zero] at hh
      have hz := (mul_eq_zero.mp hh).resolve_right (Nat.cast_ne_zero.mpr hi)
      simp [coeff_C,Ne.symm he,hz]
    rw [hC,eval_C] at hp
    rw [hC,hp,map_zero]

omit [Fintype I] in
def selectCoords (i : J → I) : (I → ℂ) →ₗ[ℂ] (J → ℂ) where
  toFun v := v ∘ i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] in
theorem directions_pull (i : J → I) (A : Set ℂ) (x : I → ℂ) :
    directions A (x ∘ i) = (directions A x).map (selectCoords i) := by
  unfold directions
  rw [← Submodule.map_comp]
  rfl

/-- A maximal set of freely variable coordinates controls every direction. -/
theorem exists_coordinates (A : Set ℂ) (x : I → ℂ) :
    ∃ s : Finset I, directions A (x ∘ ((↑) : s → I)) = ⊤ ∧
      finrank ℂ (directions A x) ≤ s.card := by
  classical
  let free (s : Finset I) := ∀ y : I → ℂ, ∃ z ∈ directions A x, ∀ i ∈ s, z i = y i
  let U := Finset.univ.filter free
  have he : ∅ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => ⟨0,Submodule.zero_mem _,by simp⟩⟩
  obtain ⟨s,hs,hm⟩ := Finset.exists_max_image U Finset.card ⟨∅,he⟩
  have hs' := (Finset.mem_filter.mp hs).2
  let i : s → I := Subtype.val
  refine ⟨s,?_,?_⟩
  · rw [directions_pull]
    apply top_unique
    intro y _
    obtain ⟨z,hz,hy⟩ := hs' (fun j => if h : j ∈ s then y ⟨j,h⟩ else 0)
    exact ⟨z,hz,funext fun j => by simpa [selectCoords,j.property] using hy j j.property⟩
  let P := (selectCoords i).comp (directions A x).subtype
  have hi : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro z hz
    have hz' (j) (h : j ∈ s) : z.val j = 0 := congrFun hz ⟨j,h⟩
    change z = 0
    apply Subtype.ext
    funext j
    change z.val j = 0
    by_contra hj
    have hjs : j ∉ s := fun h => hj (hz' j h)
    have hf : free (insert j s) := by
      intro y
      obtain ⟨v,hv,hy⟩ := hs' y
      let c := (y j - v j) / z.val j
      refine ⟨v + c • z.val,Submodule.add_mem _ hv (Submodule.smul_mem _ c z.property),?_⟩
      intro k hk
      change v k + c * z.val k = y k
      rcases Finset.mem_insert.mp hk with he|he
      · subst k
        rw [show c * z.val j = y j - v j from div_mul_cancel₀ _ hj]
        ring
      rw [hz' k he,mul_zero,add_zero,hy k he]
    have h := hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩)
    rw [Finset.card_insert_of_notMem hjs] at h
    omega
  simpa using LinearMap.finrank_le_finrank_of_injective hi

theorem append_bound {h a : ℕ} (A : Set ℂ) (w : Fin h → ℂ) (x : Fin a → ℂ) :
    finrank ℂ (directions A (Fin.append w x)) ≤ finrank ℂ (directions A w) +
      finrank ℂ (directions (A ∪ Set.range w) x) := by
  let S := directions A (Fin.append w x)
  let W := directions A w
  let X := directions (A ∪ Set.range w) x
  let F := (selectCoords (Fin.castAdd a : Fin h → _)).comp S.subtype
  let G := ((selectCoords (Fin.natAdd h : Fin a → _)).comp S.subtype).comp F.ker.subtype
  have hf : F.range ≤ W := by
    rintro _ ⟨⟨_,δ,hδ,rfl⟩,rfl⟩
    exact ⟨δ,hδ,funext fun i => by simp [F,selectCoords,evaluateAt]⟩
  have hg : G.range ≤ X := by
    rintro _ ⟨⟨⟨_,δ,hδ,rfl⟩,he⟩,rfl⟩
    refine ⟨δ,?_,funext fun i => by simp [G,selectCoords,evaluateAt]⟩
    rintro z (hz|⟨i,rfl⟩)
    · exact hδ z hz
    have hh : δ (Fin.append w x (Fin.castAdd a i)) = 0 := congrFun he i
    simpa using hh
  have hi : Function.Injective G := by
    intro u v he
    apply Subtype.ext
    apply Subtype.ext
    funext i
    refine Fin.addCases ?_ ?_ i
    · exact fun j => (congrFun u.property j).trans (congrFun v.property j).symm
    · exact fun j => congrFun he j
  rw [←F.finrank_range_add_finrank_ker,←LinearMap.finrank_range_of_inj hi]
  exact Nat.add_le_add (Submodule.finrank_mono hf) (Submodule.finrank_mono hg)

end
end ZilberPink.ArithmeticDerivation
