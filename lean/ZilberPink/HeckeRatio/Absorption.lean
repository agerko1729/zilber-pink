import ZilberPink.PlaneCurves.Criterion
import ZilberPink.HeckeRatio.Bounds

/-!
# Absorbing subpower Hecke height bounds

One local-to-global estimate on the first invariant suffices.
The Hecke height comparison bounds the other invariant, and the
least determinant bound absorbs the subpower term. The first
invariant has height polynomial in its own degree whenever
the field of the pair has controlled degree over it.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget

open Set ConjugateCount Precision.LineApprox IncidenceCount
noncomputable section

private theorem log_power_le_rpow (e : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 1 ≤ x → (1+Real.log x)^e ≤ B*x^ε := by
  let B := Real.exp ε * (e.factorial:ℝ) / ε^e
  refine ⟨B,by unfold B;positivity,fun x hx => ?_⟩
  have hl := Real.log_nonneg hx
  have he := Real.pow_div_factorial_le_exp _ (show 0 ≤ ε*(1+Real.log x) by positivity) e
  rw [div_le_iff₀ (by positivity),mul_pow,mul_add,mul_one,Real.exp_add,mul_comm ε (Real.log x),
    ←Real.rpow_def_of_pos (by positivity)] at he
  apply le_of_mul_le_mul_left _ (pow_pos hε e)
  calc
    _ ≤ _ := he
    _ = ε^e * (B*x^ε) := by unfold B;field_simp

/-- The least determinant grows polynomially in the height. A
subpower estimate in that determinant can be absorbed. -/
private theorem absorb_index (A : ℝ) (hA : 1 ≤ A) (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (B : ℝ) (e : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ d h x : ℝ, 1 ≤ d → 0 ≤ h → 1 ≤ x →
        x ≤ (A*d*(1+h))^k → h ≤ B*d^e*x^ε → h ≤ C*d^(2*e+1) := by
  let ε := 1/(2*(k:ℝ)+1)
  have hε : 0 < ε := by unfold ε;positivity
  have hε' : (k:ℝ)*(ε*2) ≤ 1 := by
    rw [show (k:ℝ)*(ε*2) = 2*k/(2*(k:ℝ)+1) by unfold ε;ring,div_le_one (by positivity)]
    linarith
  refine ⟨ε,hε,fun B e => ⟨1+2*B^2*A,by positivity,fun d h x hd hh hx hx' ha => ?_⟩⟩
  by_cases hz : h ≤ 1
  · exact hz.trans (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) (one_le_pow₀ hd))
  have ht : 1 ≤ A*d*(1+h) := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hA hd) (le_add_of_nonneg_right hh)
  have hb : (x^ε)^2 ≤ A*d*(1+h) := by
    rw [←Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat]
    refine (Real.rpow_le_rpow (by positivity) hx' (by positivity)).trans ?_
    rw [←Real.rpow_natCast_mul (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le ht hε').trans_eq (Real.rpow_one _)
  have hp : 0 < h := by linarith
  apply le_of_mul_le_mul_right _ hp
  calc
    h*h ≤ (B*d^e*x^ε)^2 := by rw [←pow_two];exact pow_le_pow_left₀ hh ha _
    _ ≤ (B*d^e)^2*(A*d*(1+h)) := by
      rw [mul_pow];exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (B*d^e)^2*(A*d*(2*h)) := by gcongr;linarith
    _ = (2*B^2*A)*d^(2*e+1)*h := by rw [pow_succ d (2*e),mul_comm 2 e,pow_mul];ring
    _ ≤ _ := by gcongr;linarith

private theorem height_shift (K : IntermediateField ℚ ℂ) [NumberField K] (x : K) :
    absoluteHeight x ≤ 769+absoluteHeight (x-768) := by
  have h := Height.logHeight₁_add_le (x-768) 768
  rw [sub_add_cancel,NumberField.totalWeight_eq_finrank] at h
  have hr : Height.logHeight₁ (768:K) ≤ (768:ℝ)*Module.finrank ℚ K*Real.log 2 :=
    Precision.HeightLE.natCast 768
  have hp : (0:ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  unfold absoluteHeight
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  nlinarith only [h,hr,mul_le_mul_of_nonneg_left hl hp.le]

/-- A one-sided height estimate at a specified determinant. The
first coordinate is shifted by the normalization of the modular
function. Both arguments of the relation are classical invariants. -/
def SubpowerMatch (R : ℂ → ℂ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K) (N : ℕ),
      R x y → 0 < N → Correspondence N x y → (x:ℂ) ∉ Andre.singular →
        absoluteHeight (x-768) ≤ C*((Module.finrank ℚ K:ℝ)*(1+Real.log N))^e + C*(N:ℝ)^ε

theorem SubpowerMatch.field {R : ℂ → ℂ → Prop} (h : SubpowerMatch R) :
    ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K),
      R x y → relatedJ x y → (x:ℂ) ∉ Andre.singular →
        absoluteHeight x + absoluteHeight y ≤ C*(Module.finrank ℚ K:ℝ)^e := by
  obtain ⟨A,k,hA,ha⟩ := IsogenyHeight.correspondence_cost
  obtain ⟨ε,hε,hε'⟩ := absorb_index (2*A) (by linarith) k
  obtain ⟨D,hD,hdiff⟩ := invariant_height_difference
  obtain ⟨B,e,hB,hb⟩ := h ε hε
  obtain ⟨L,hL,hl⟩ := log_power_le_rpow e hε
  obtain ⟨M,hM,hm⟩ := log_power_le_rpow 1 hε
  let U := 2*(769+B*L+B)+D+12*M
  obtain ⟨C,hC,hc⟩ := hε' U e
  refine ⟨C,2*e+1,hC,?_⟩
  intro K _ x y hr hv ho
  obtain ⟨N,hN,ht,hn⟩ := ha K x y hv
  let d : ℝ := Module.finrank ℚ K
  let H := absoluteHeight x+absoluteHeight y
  have hd : 1 ≤ d := Nat.one_le_cast.mpr Module.finrank_pos
  have hH : 0 ≤ H := by unfold H absoluteHeight;positivity
  have hN' : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hp : (1:ℝ) ≤ (N:ℝ)^ε := Real.one_le_rpow hN' hε.le
  let v := d^e*(N:ℝ)^ε
  have hv : (N:ℝ)^ε ≤ v := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hd)
  have hv' : 1 ≤ v := hp.trans hv
  have hx : absoluteHeight x ≤ (769+B*L+B)*v := by
    have he := (hb K x y N hr hN ht ho)
    rw [mul_pow] at he
    have hh := mul_le_mul_of_nonneg_left (hl _ hN') (show 0 ≤ B*d^e by positivity)
    have hB' := mul_le_mul_of_nonneg_left hv hB
    change absoluteHeight (x-768) ≤ B*(d^e*(1+Real.log N)^e)+B*(N:ℝ)^ε at he
    unfold v at hB' hv' ⊢
    nlinarith only [he,hh,hB',hv',height_shift K x]
  have hy : absoluteHeight y ≤ absoluteHeight x + (D+12*M)*v := by
    have he := (abs_le.mp (hdiff K x y N hN ht)).2
    have hh := (hm _ hN').trans (mul_le_mul_of_nonneg_left hv hM)
    rw [pow_one] at hh
    nlinarith only [he,hh,le_mul_of_one_le_right hD hv']
  apply hc d H _ hd hH hN'
  · rw [add_assoc] at hn
    change (N:ℝ) ≤ (A*d*(2+H))^k at hn
    refine hn.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    nlinarith only [mul_nonneg (show 0 ≤ A*d by positivity) hH]
  rw [mul_assoc]
  change H ≤ U*v
  unfold H U
  nlinarith only [hx,hy]

/-- If the pair has a field of degree linear in the degree of
its first coordinate, the first height is polynomial in that degree. -/
theorem SubpowerMatch.first {R : ℂ → ℂ → Prop} (h : SubpowerMatch R)
    (hfield : ∃ D : ℕ, ∀ {x y : ℂ}, IsAlgebraic ℚ x → R x y →
      ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K),
        Module.finrank ℚ K ≤ D*(minpoly ℚ x).natDegree ∧ x ∈ K ∧ y ∈ K) :
    ∃ (C : ℝ) (e : ℕ), ∀ x y : ℂ, R x y → IsAlgebraic ℚ x →
      relatedJ x y → x ∉ Andre.singular → polyHeight C e x := by
  obtain ⟨A,e,hA,ha⟩ := h.field
  obtain ⟨D,hd⟩ := hfield
  refine ⟨A*(D:ℝ)^e,e,fun x y hh hx hr ho => ?_⟩
  obtain ⟨K,hK,hdeg,hs,ht⟩ := hd hx hh
  letI := hK
  let s : K := ⟨x,hs⟩
  let t : K := ⟨y,ht⟩
  have hu : 0 ≤ absoluteHeight t := by unfold absoluteHeight;positivity
  have hv := (le_add_of_nonneg_right hu).trans (ha K s t hh hr ho)
  refine ⟨hx,height_of_field K s rfl (hv.trans ?_)⟩
  rw [mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hdeg) _) hA

end
end ZilberPink.Legendre.CM.Node.HeckeTarget

/-!
# Specializing a plane equation at all algebraic pairs

Every algebraic pair on the given curve imposes a linear equation
over the algebraic numbers on its coefficient tuple. Specialize the
tuple preserving all these equations at once. Take the specialization
close enough to preserve the support and a nonzero diagonal value.

If the highest pure power of the second coordinate occurs, a field
of degree linear in the degree of the first suffices for the pair.
Finally, translation between J and J+768 preserves the coefficients
of the highest pure powers.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget

open MvPolynomial Set Filter Coordinates
open scoped Topology
noncomputable section

private abbrev Mon := Fin 2 →₀ ℕ

private def form {R : Type*} [CommSemiring R] (S : Finset Mon) (a : Mon → R) : MvPolynomial (Fin 2) R :=
  ∑ i ∈ S, monomial i (a i)

private theorem coeff_form {R : Type*} [CommSemiring R] (S : Finset Mon) (a : Mon → R) (j : Mon) :
    (form S a).coeff j = if j ∈ S then a j else 0 := by
  classical
  simp only [form,coeff_sum,coeff_monomial,Finset.sum_ite_eq']

private theorem linear_equation {n : ℕ} (S : Finset Mon) (j : Mon → Fin n)
    {u v : Vec n} (h : Specialization.Specializes u v) (x : Vec 2) (hx : ∀ i, IsAlgebraic ℚ (x i))
    (he : eval x (form S (u ∘ j)) = 0) : eval x (form S (v ∘ j)) = 0 := by
  classical
  let K := algebraicClosure ℚ ℂ
  have hc (i : Mon) : (i.prod fun a b => x a ^ b) ∈ K := by
    apply K.prod_mem
    exact fun k _ => K.pow_mem (mem_algebraicClosure_iff.mpr (hx k)) (i k)
  let c (i : Mon) : Coeff := ⟨i.prod fun a b => x a ^ b,hc i⟩
  let G : MvPolynomial (Fin n) Coeff := ∑ i ∈ S, X (j i)*C (c i)
  have hh (w : Vec n) : Specialization.value w G = eval x (form S (w ∘ j)) := by
    simp only [G,form,map_sum,Specialization.value,map_mul,eval₂Hom_X',eval₂Hom_C,
      eval_monomial,Function.comp_apply]
    rfl
  exact (hh v).symm.trans (h G ((hh u).trans he))

/-- The specialized equation has the same support. It vanishes
at every algebraic point of the original equation. -/
theorem plane_specialize (F : MvPolynomial (Fin 2) ℂ) (z : ℂ) (hz : eval ![z,z] F ≠ 0) :
    ∃ G : MvPolynomial (Fin 2) Coeff, G.support = F.support ∧ aeval ![z,z] G ≠ 0 ∧
      ∀ x : Vec 2, (∀ i, IsAlgebraic ℚ (x i)) → eval x F = 0 → aeval x G = 0 := by
  classical
  let S := F.support
  have hF : F ≠ 0 := by intro h;exact hz (by rw [h,map_zero])
  obtain ⟨a,ha⟩ : S.Nonempty := by unfold S; simpa only [Finset.nonempty_iff_ne_empty,Ne,support_eq_empty] using hF
  let e := Fintype.equivFin S
  let j := fun i : Mon => if h : i ∈ S then e ⟨i,h⟩ else e ⟨a,ha⟩
  let u := fun k => F.coeff (e.symm k).val
  have hcoeff (i) (hi : i ∈ S) : u (j i) = F.coeff i := by
    simp only [u,j,dif_pos hi,Equiv.symm_apply_apply]
  have he : form S (u ∘ j) = F := by
    apply MvPolynomial.ext
    intro i
    rw [coeff_form]
    split
    · exact hcoeff i ‹_›
    exact (notMem_support_iff.mp ‹_›).symm
  have hcont : Continuous (fun w : Vec (Fintype.card S) => eval ![z,z] (form S (w ∘ j))) := by
    simp only [form,map_sum,eval_monomial,Function.comp_apply]
    fun_prop
  have h₁ : ∀ᶠ w in 𝓝 u, eval ![z,z] (form S (w ∘ j)) ≠ 0 :=
    hcont.continuousAt.eventually_ne (by rw [he];exact hz)
  have h₂ : ∀ᶠ w in 𝓝 u, ∀ k, w k ≠ 0 :=
    eventually_all.mpr fun k => (continuous_apply k).continuousAt.eventually_ne
      (mem_support_iff.mp (e.symm k).property)
  obtain ⟨v,⟨hv,hv'⟩,hal,hs⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense u) _ (h₁.and h₂)
  let b := fun i : Mon => (⟨v (j i),mem_algebraicClosure_iff.mpr (hal _)⟩ : Coeff)
  let G := form S b
  have hb (x : Vec 2) : aeval x G = eval x (form S (v ∘ j)) := by
    simp only [G,form,map_sum,aeval_monomial,eval_monomial]
    rfl
  refine ⟨G,?_,(hb _).trans_ne hv,fun x hx ht => ?_⟩
  · ext i
    change i ∈ (form S b).support ↔ i ∈ S
    rw [mem_support_iff,coeff_form]
    have hn : b i ≠ 0 := fun h => hv' (j i) (congrArg (fun w : Coeff => (w:ℂ)) h)
    by_cases h : i ∈ S <;> simp [h,hn]
  rw [hb]
  exact linear_equation S j hs x hx (by rwa [he])

private theorem field_of_equation (F : MvPolynomial (Fin 2) Coeff) {d : ℕ}
    (ht : F.totalDegree ≤ d) (hy : F.coeff (Finsupp.single 1 d) ≠ 0)
    {L : IntermediateField ℚ ℂ} [NumberField L] (hc : ∀ i, (↑(F.coeff i):ℂ) ∈ L)
    (x : L) {y : ℂ} (h : aeval ![(x:ℂ),y] F = 0) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K), L ≤ K ∧ y ∈ K ∧
      Module.finrank ℚ K ≤ Module.finrank ℚ L*d := by
  classical
  let c := fun i : Mon => (⟨↑(F.coeff i),hc i⟩ : L)
  let P := ∑ i ∈ F.support, Polynomial.monomial (i 1) (c i*x^(i 0))
  have hs {i : Mon} (hi : i ∈ F.support) : i 0+i 1 ≤ d := by
    have h' := (le_totalDegree hi).trans ht
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at h'
  have hd' : P.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (Polynomial.natDegree_monomial_le _).trans ((Nat.le_add_left _ _).trans (hs hi))
  let t : Mon := Finsupp.single 1 d
  have he : P.coeff d = c t := by
    rw [show P.coeff d = ∑ i ∈ F.support, (Polynomial.monomial (i 1) (c i*x^(i 0))).coeff d
      from Polynomial.finsetSum_coeff .., Finset.sum_eq_single t]
    · simp [t]
    · intro i hi hne
      have hd : i 1 ≠ d := by
        intro he
        have hg : i 0 = 0 := by have := hs hi;omega
        apply hne;ext j;fin_cases j <;> simp [t,hg,he]
      simp [Polynomial.coeff_monomial,hd]
    exact fun h => (h (mem_support_iff.mpr hy)).elim
  have hP : P ≠ 0 := by
    intro hn
    rw [hn,Polynomial.coeff_zero] at he
    exact hy (Subtype.ext (congrArg (fun u : L => (u:ℂ)) he.symm))
  have heval : Polynomial.aeval y P = 0 := by
    rw [aeval_def,eval₂_eq'] at h
    simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at h
    simp only [P,map_sum,Polynomial.aeval_monomial,map_mul,map_pow,mul_assoc]
    exact h
  have hi : IsIntegral L y := (show IsAlgebraic L y from ⟨P,hP,heval⟩).isIntegral
  obtain ⟨K,hK,hL,hy',hd⟩ := Energy.Characters.Equation.field_of_root (minpoly.monic hi) (minpoly.aeval L y)
  have hv := Polynomial.natDegree_le_of_dvd (minpoly.dvd L y heval) hP
  exact ⟨K,hK,hL,hy',hd.trans (Nat.mul_le_mul_left _ (hv.trans hd'))⟩

/-- A field containing both classical invariants has degree
at most a fixed multiple of the degree of the first. -/
theorem plane_field (F : MvPolynomial (Fin 2) Coeff) {d : ℕ}
    (ht : F.totalDegree ≤ d) (hy : F.coeff (Finsupp.single 1 d) ≠ 0) :
    ∃ D : ℕ, ∀ {x y : ℂ}, IsAlgebraic ℚ x → aeval ![x-768,y-768] F = 0 →
      ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K),
        Module.finrank ℚ K ≤ D*(minpoly ℚ x).natDegree ∧ x ∈ K ∧ y ∈ K := by
  classical
  let S := F.support.image fun i => (↑(F.coeff i):ℂ)
  let E := IntermediateField.adjoin ℚ (S : Set ℂ)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin (by
    intro c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    exact (mem_algebraicClosure_iff.mp (F.coeff i).property).isIntegral)
  refine ⟨Module.finrank ℚ E*d,fun {x y} hx hh => ?_⟩
  let T := IntermediateField.adjoin ℚ {x}
  have : FiniteDimensional ℚ T := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  let L := E ⊔ T
  have : NumberField L := NumberField.of_module_finite ℚ L
  have hm : x ∈ L := (show T ≤ L from le_sup_right) (IntermediateField.mem_adjoin_simple_self ℚ x)
  have hc (i) : (↑(F.coeff i):ℂ) ∈ L := by
    by_cases hi : i ∈ F.support
    · exact (show E ≤ L from le_sup_left)
        (IntermediateField.subset_adjoin ℚ _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩))
    rw [notMem_support_iff.mp hi];exact L.zero_mem
  let s : L := ⟨x,hm⟩
  obtain ⟨K,hK,hi,hj,hd⟩ := field_of_equation F ht hy hc (s-768) hh
  refine ⟨K,hK,?_,hi hm,?_⟩
  · rw [←IntermediateField.adjoin.finrank hx.isIntegral,mul_right_comm]
    exact hd.trans (Nat.mul_le_mul_right _ (IntermediateField.finrank_sup_le E T))
  change y-768 ∈ K at hj
  rw [←sub_add_cancel y 768]
  exact K.add_mem hj (K.natCast_mem 768)

private abbrev Plane := MvPolynomial (Fin 2) ℂ

def shiftPlane : Plane →+* Plane := eval₂Hom C (fun i => X i + C 768)

theorem shiftPlane_eval (p : Plane) (x y : ℂ) :
    eval ![x-768,y-768] (shiftPlane p) = eval ![x,y] p := by
  rw [shiftPlane,map_eval₂Hom]
  have h : (eval ![x-768,y-768]).comp C = RingHom.id ℂ := by ext; simp
  have ht : (fun i : Fin 2 => eval ![x-768,y-768] (X i+C 768)) = ![x,y] := by
    funext i
    fin_cases i <;> simp
  rw [h,ht]
  rfl

private theorem shift_monomial (n : Fin 2 →₀ ℕ) (c : ℂ) :
    let p := monomial n c
    (shiftPlane p).totalDegree ≤ p.totalDegree ∧
      (shiftPlane p = p ∨ (shiftPlane p-p).totalDegree < p.totalDegree) := by
  apply induction_on_monomial (motive:=fun p : Plane =>
    (shiftPlane p).totalDegree ≤ p.totalDegree ∧
      (shiftPlane p = p ∨ (shiftPlane p-p).totalDegree < p.totalDegree))
  · intro a
    simp [shiftPlane]
  intro p i hp
  by_cases hz : p = 0
  · simp [hz]
  have hx : shiftPlane (X i) = X i + C 768 := eval₂Hom_X' ..
  have hd : (p*X i).totalDegree = p.totalDegree+1 := by
    rw [totalDegree_mul_of_isDomain hz (X_ne_zero i),totalDegree_X]
  have hl : (shiftPlane p*C 768).totalDegree ≤ p.totalDegree :=
    (totalDegree_mul ..).trans (by simpa using hp.1)
  rw [hd,map_mul,hx,mul_add]
  constructor
  · refine (totalDegree_add ..).trans (max_le ?_ (hl.trans (Nat.le_succ _)))
    exact (totalDegree_mul ..).trans (by simp only [totalDegree_X];omega)
  right
  rw [show shiftPlane p*X i+shiftPlane p*C 768-p*X i =
    (shiftPlane p-p)*X i+shiftPlane p*C 768 by ring]
  refine lt_of_le_of_lt (totalDegree_add ..) (max_lt ?_ (Nat.lt_succ_of_le hl))
  rcases hp.2 with he | hh
  · simp [he]
  exact lt_of_le_of_lt (totalDegree_mul ..) (by simp only [totalDegree_X];omega)

theorem shiftPlane_top (p : Plane) {d : ℕ} (hd : 0 < d) (hp : p.totalDegree ≤ d) :
    (shiftPlane p).totalDegree ≤ d ∧
      ∀ i : Fin 2, (shiftPlane p).coeff (Finsupp.single i d) = p.coeff (Finsupp.single i d) := by
  have h : (shiftPlane p-p).totalDegree ≤ d-1 := by
    rw [p.as_sum,map_sum,←Finset.sum_sub_distrib]
    apply totalDegree_finsetSum_le
    intro m hm
    rcases (shift_monomial m (p.coeff m)).2 with he | ht
    · rw [he,sub_self,totalDegree_zero];exact Nat.zero_le _
    rw [totalDegree_monomial _ (mem_support_iff.mp hm)] at ht
    have hc := (le_totalDegree hm).trans hp
    exact Nat.le_sub_one_of_lt (ht.trans_le hc)
  constructor
  · rw [←sub_add_cancel (shiftPlane p) p]
    exact (totalDegree_add ..).trans (max_le (h.trans (Nat.sub_le ..)) hp)
  intro i
  rw [←sub_eq_zero,←coeff_sub,←notMem_support_iff]
  intro hi
  have hn := (le_totalDegree hi).trans h
  rw [Finsupp.sum_single_index (by rfl)] at hn
  omega

end
end ZilberPink.Legendre.CM.Node.HeckeTarget
