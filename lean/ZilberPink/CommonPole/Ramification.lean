import Mathlib.Algebra.Polynomial.Splits
import ZilberPink.CommonPole.Arithmetic
import ZilberPink.HeckeLiftDetect

/-! A small value relative to the constant term locates a nearby root. -/

namespace ZilberPink.Legendre.ModularValuation

open Polynomial
noncomputable section

variable (V : ValuationSubring ℂ) {x t : ℂ}

private theorem small_factor {s : Multiset ℂ} {u : ℂ → ℂ} {M : ℕ} (hm : s.card ≤ M)
    (hx : x ∉ V) (hp : x*(s.map u).prod ∈ V) :
    ∃ r ∈ s, V.valuation (u r) < 1 ∧ x*(u r)^M ∈ V := by
  classical
  let v := V.valuation
  have hs : s.toFinset.Nonempty := by
    by_contra h
    have he : s = 0 := by simpa using h
    exact hx (by simpa [he] using hp)
  obtain ⟨r,hr,h⟩ := Finset.exists_min_image s.toFinset (fun a => v (u a)) hs
  have he (q : Multiset ℂ) (hq : ∀ a ∈ q, a ∈ s) : v (u r)^q.card ≤ v (q.map u).prod := by
    induction q using Multiset.induction_on with
    | empty => simp
    | cons a q ih =>
      rw [Multiset.card_cons,pow_succ',Multiset.map_cons,Multiset.prod_cons,map_mul]
      exact mul_le_mul' (h a (Multiset.mem_toFinset.mpr (hq a (by simp))))
        (ih (fun a ha => hq a (Multiset.mem_cons_of_mem ha)))
  have hh : v x * v (u r)^s.card ≤ 1 := by
    have hp' := (V.valuation_le_one_iff _).mpr hp
    rw [map_mul] at hp'
    exact (mul_le_mul_right (he s (fun _ h => h)) _).trans hp'
  have hv : v (u r) < 1 := by
    by_contra! h
    exact hx ((V.valuation_le_one_iff _).mp ((le_mul_of_one_le_right' (one_le_pow₀ h)).trans hh))
  refine ⟨r,Multiset.mem_toFinset.mp hr,hv,(V.valuation_le_one_iff _).mp ?_⟩
  rw [map_mul,map_pow]
  exact (mul_le_mul_right (pow_le_pow_of_le_one (zero_le) hv.le hm) _).trans hh

theorem pole_root {p : Polynomial ℂ} {M : ℕ} (hd : p.natDegree ≤ M)
    (hx : x ∉ V) (h₀ : p.eval 0 ≠ 0) (h : x*(p.eval t/p.eval 0) ∈ V) :
    ∃ r, p.eval r = 0 ∧ x*((r-t)/t)^M ∈ V := by
  have hp : p ≠ 0 := by rintro rfl; simp at h₀
  have hs := IsAlgClosed.splits p
  let u := fun r : ℂ => (t-r)/(0-r)
  have e : p.eval t / p.eval 0 = (p.roots.map u).prod := by
    rw [hs.eval_eq_prod_roots,hs.eval_eq_prod_roots,mul_div_mul_left _ _ (leadingCoeff_ne_zero.mpr hp)]
    exact Multiset.prod_map_div.symm
  rw [e] at h
  obtain ⟨r,hr,ha,hb⟩ := small_factor V (hs.natDegree_eq_card_roots ▸ hd) hx h
  have he : p.eval r = 0 := (mem_roots hp).mp hr
  have hr₀ : r ≠ 0 := fun e => h₀ (e ▸ he)
  let v := V.valuation
  have eq : u r = (r-t)/r := by unfold u;rw [zero_sub,div_neg,←neg_div,neg_sub]
  rw [eq,map_div₀] at ha
  have hv : v (t-r) < v r := by
    rw [v.map_sub_swap]
    exact (div_lt_one₀ (v.pos_iff.mpr hr₀)).mp ha
  have hval := v.map_eq_of_sub_lt hv
  refine ⟨r,he,(V.valuation_le_one_iff _).mp ?_⟩
  rw [map_mul,map_pow,map_div₀,hval]
  simpa only [eq,map_mul,map_pow,map_div₀] using (V.valuation_le_one_iff _).mpr hb

end
end ZilberPink.Legendre.ModularValuation

/-!
# Extracting a nearby fixed-degree Hecke image at a pole

Use the reverse correspondence. The sheet with diagonal entries
`(k,1)` has leading term equal to the kth power of the invariant.
Comparing the reverse product at the expected image and at an
integral invariant locates a nearby root of that product.
-/

namespace ZilberPink.Legendre.ModularValuation

open CM Delta Polynomial
noncomputable section

variable {k : ℕ} (V : ValuationSubring ℂ) {x t X : ℂ}

private def j (z : ℂ) := J z + 768
private def powerProduct (k : ℕ) (f : ℂ → ℂ) (c z : ℂ) :=
  ∏ A : Rep k, (f z - c*j (frac A.mat z))

private theorem product_modular (hk : 0 < k) {f : ℂ → ℂ} (hf : Modular f) {c : ℂ} (hc : c ≠ 0) :
    Modular (powerProduct k f c) := by
  have he (z) : powerProduct k f c z = c^Fintype.card (Rep k) * heckeProduct k (f z/c-768) z := by
    unfold powerProduct heckeProduct
    rw [←Finset.card_univ,←Finset.prod_const,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro A _
    unfold j
    field_simp
    ring
  constructor
  · intro z hz
    refine Finset.analyticAt_fun_prod _ fun A _ => ?_
    have h := (modular_J.analytic _ (frac_pos (A.det_pos hk) hz)).comp (analytic_frac (A.det_pos hk) hz)
    exact (hf.analytic z hz).sub (analyticAt_const.mul (h.add analyticAt_const))
  · intro z hz
    rw [he,he,hf.inv z hz,(modular_heckeProduct hk _).inv z hz]
  · intro z hz
    rw [he,he,hf.shift z hz,(modular_heckeProduct hk _).shift z hz]

private theorem highest (hk : 0 < k) : ∃ A : Rep k, A.triple.1 = k := by
  have h := (mem_triangularIndices hk (k,0,1)).mpr (by simp)
  obtain ⟨A,_,he⟩ := Finset.mem_image.mp h
  exact ⟨A,congrArg Prod.fst he⟩

def powerIndex (k : ℕ) := k * Fintype.card (Rep k)

theorem powerIndex_pos (hk : 0 < k) : 0 < powerIndex k :=
  Nat.mul_pos hk (Fintype.card_pos_iff.mpr ⟨(highest hk).choose⟩)

private theorem sheet_top (hk : 0 < k) (A : Rep k) :
    Term (Q k) (2*k*k) (fun z => j (frac A.mat z)) (if A.triple.1 = k then 1 else 0) := by
  let S := Node.repSheet hk A
  have hs : Term (Q k) (2*(A.triple.1*A.triple.1)) (fun z => J (frac A.mat z)) (S.u⁻¹^2) :=
    term_comp hk S.kp S.ne S.int S.inv S.upper S.nome
  obtain ⟨he,hb⟩ := A.triple_prop hk
  have hi : A.triple.1 ≤ k := (Nat.le_mul_of_pos_right A.triple.1 (show 0 < A.triple.2.2 by omega)).trans_eq he
  have hj : Term (Q k) (2*k*k) (fun z => J (frac A.mat z)) (if A.triple.1 = k then 1 else 0) := by
    split
    · rename_i hh
      have hd : A.triple.2.2 = 1 := by
        rw [hh] at he
        exact Nat.eq_of_mul_eq_mul_left hk (he.trans (mul_one k).symm)
      have hu : S.u = 1 := by
        change Q A.triple.2.2 1 ^ A.triple.2.1 = 1
        rw [show A.triple.2.1 = 0 by omega,pow_zero]
      simpa only [hh,hu,inv_one,one_pow,mul_assoc] using hs
    rename_i hh
    exact hs.raise (Q_limit hk) (Q_ne _) (by nlinarith [lt_of_le_of_ne hi hh])
  have h := (Term.const (q:=Q k) (O.natCast_mem 768)).raise (Q_limit hk) (Q_ne _) (show 0 < 2*k*k by positivity)
  simpa [j] using hj.add h

private theorem prod_term {ι : Type} (s : Finset ι) {a : ι → ℂ} {f : ι → ℂ → ℂ} {m : ℕ}
    (h : ∀ i ∈ s, LocalTerm V k m (f i) (a i)) :
    LocalTerm V k (m*s.card) (fun z => ∏ i ∈ s, f i z) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LocalTerm.of_term (V:=V) (Term.const (q:=Q k) O.one_mem)
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,mul_add,mul_one,add_comm] using
      (h i (by simp)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem product_term (hk : 0 < k) {f : ℂ → ℂ} {a c : ℂ} (hc : c ∈ V)
    (h : LocalTerm V k (2*k*k) f a) :
    LocalTerm V k (2*k*powerIndex k) (powerProduct k f c)
      (∏ A : Rep k, (a-c*(if A.triple.1 = k then 1 else 0))) := by
  unfold powerIndex powerProduct
  rw [←mul_assoc]
  exact prod_term V Finset.univ (fun A _ => h.sub ((LocalTerm.of_term (sheet_top hk A)).smul hc))

/-- Only the leading coefficient needs to be small. Each lower
term has at least one spare inverse power of the parameter. -/
private theorem term_value {f : ℂ → ℂ} {n : ℕ} {a z : ℂ}
    (hk : 0 < k) (hn : 0 < n) (ht : t ≠ 0) (hi : t⁻¹ ∈ V) (hs : X/t ∈ V)
    (hz : 0 < z.im) (hj : J z/t ∈ V) (ha : X*a ∈ V)
    (hf : Modular f) (h : LocalTerm V k (2*k*n) f a) : X*f z/t^n ∈ V := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*k*n ≠ 0 by positivity)
  rw [hm] at h
  obtain ⟨p,hp,ep⟩ := LocalTerm.polynomial hk (hf.subtractPower modular_J a n) (h.subtractPower hk hm.symm)
  have hd : p.natDegree < n := lt_of_mul_lt_mul_left (by omega : 2*k*p.natDegree < 2*k*n) (Nat.zero_le _)
  have hs' : X*aeval (J z) p / t^n ∈ V := by
    rw [aeval_def,eval₂_eq_sum_range,Finset.mul_sum,Finset.sum_div]
    apply V.toSubring.sum_mem
    intro i hi'
    have hi'' : i+1 ≤ n := by have := Finset.mem_range.mp hi';omega
    have he : X*((p.coeff i:ℂ)*J z^i)/t^n = (p.coeff i:ℂ) * (J z/t)^i * (X/t) * t⁻¹^(n-(i+1)) := by
      rw [inv_pow_sub₀ ht hi'',pow_succ,div_pow]
      field_simp
    change X*((p.coeff i:ℂ)*J z^i)/t^n ∈ V
    rw [he]
    exact V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (p.coeff i).property
      (V.toSubring.pow_mem hj _)) hs) (V.toSubring.pow_mem hi _)
  rw [show X*f z/t^n = (X*a)*(J z/t)^n + X*aeval (J z) p/t^n by rw [div_pow,ep z hz];ring]
  exact V.toSubring.add_mem (V.toSubring.mul_mem ha (V.toSubring.pow_mem hj _)) hs'

private theorem variable_value (hk : 0 < k) {z c : ℂ} (hz : 0 < z.im) (he : j z = t)
    (ht : t ≠ 0) (hi : t⁻¹ ∈ V) (hs : X/t ∈ V) (hc : c ∈ V) (hd : X*(c-1) ∈ V) :
    X*powerProduct k (fun w => c*j w^k) 1 z/t^powerIndex k ∈ V := by
  classical
  let f := fun z => c*j z^k
  have hf : Modular f :=
    ⟨fun z hz => analyticAt_const.mul (((modular_J.analytic z hz).add analyticAt_const).pow k),
      fun z hz => by unfold f j;rw [modular_J.inv z hz],
      fun z hz => by unfold f j;rw [modular_J.shift z hz]⟩
  have hj : Term (Q k) (2*k) j 1 := by
    have h := (Term.const (q:=Q k) (O.natCast_mem 768)).raise (Q_limit hk) (Q_ne _) (by omega : 0 < 2*k)
    simpa [j] using (generator hk).leading.add h
  have hf' : LocalTerm V k (2*k*k) f c := by
    simpa only [one_pow,mul_one] using (LocalTerm.of_term (hj.pow k)).smul hc
  let b := fun A : Rep k => c-1*(if A.triple.1=k then 1 else 0)
  have hb : X * (∏ A : Rep k, b A) ∈ V := by
    obtain ⟨A,hA⟩ := highest hk
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ A),←mul_assoc,show b A = c-1 by simp [b,hA]]
    apply V.toSubring.mul_mem hd (V.toSubring.prod_mem ?_)
    intro B _
    unfold b
    split <;> simp only [mul_one,mul_zero,sub_zero]
    · exact V.toSubring.sub_mem hc V.one_mem
    exact hc
  have hl : J z/t ∈ V := by
    rw [show J z = t-768 from eq_sub_iff_add_eq.mpr he,sub_div,div_self ht,div_eq_mul_inv]
    exact V.toSubring.sub_mem V.one_mem (V.toSubring.mul_mem (natCast_mem V.toSubring 768) hi)
  exact term_value V hk (powerIndex_pos hk) ht hi hs hz hl hb
    (product_modular hk hf one_ne_zero) (product_term V hk V.one_mem hf')

private theorem unit_of_close {u : ℂ} (h : u-1 ∈ V.nonunits) : u ≠ 0 ∧ u⁻¹ ∈ V := by
  have he : u ∉ V.nonunits := by
    intro hu
    have h' := V.nonunits.sub_mem hu h
    simp [V.mem_nonunits_iff_or,V.one_mem] at h'
  rwa [V.mem_nonunits_iff_or,not_or,not_not] at he

private theorem fixed_product (hk : 0 < k) (hx : x ∉ V) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ powerIndex k ∧ p.eval 0 ≠ 0 ∧ (p.eval 0)⁻¹ ∈ V ∧
      ∀ z : ℂ, 0 < z.im → p.eval (J z) = powerProduct k (fun _ => 1) x⁻¹ z := by
  have hx₀ : x ≠ 0 := fun h => hx (h ▸ V.zero_mem)
  have hi := V.inv_mem_nonunits_iff.mpr (.inr hx)
  let f := fun _ : ℂ => (1:ℂ)
  have hf : Modular f := ⟨fun _ _ => analyticAt_const,fun _ _ => rfl,fun _ _ => rfl⟩
  have hh := (LocalTerm.of_term (V:=V) (Term.const (q:=Q k) O.one_mem)).promote hk (show 0 < 2*k*k by positivity)
  obtain ⟨q,hq,eq⟩ := LocalTerm.polynomial hk (product_modular hk hf (inv_ne_zero hx₀))
    (product_term V hk (V.nonunits_subset hi) hh).series
  let p := q.map (algebraMap V.toSubring ℂ)
  have hd : p.natDegree ≤ powerIndex k := natDegree_map_le.trans (le_of_mul_le_mul_left hq (by positivity))
  have ep (z) (hz : 0 < z.im) : p.eval (J z) = powerProduct k f x⁻¹ z := by
    unfold p;rw [eval_map,←aeval_def,eq z hz]
  obtain ⟨z,hz,ez⟩ := HeckeLift.exists_value 768
  have hj : J z = 0 := by simpa [HeckeDrive.value] using ez
  haveI : IsIntegrallyClosedIn V.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
  have hunit (A : Rep k) : 1-x⁻¹*j (frac A.mat z) ≠ 0 ∧ (1-x⁻¹*j (frac A.mat z))⁻¹ ∈ V := by
    have ha : Correspondence k 768 (j (frac A.mat z)) := ⟨z,hz,ez,A.mat,A.det,rfl⟩
    have hb := mem_of_correspondence V.toSubring hk ha (natCast_mem V.toSubring 768)
    apply unit_of_close V
    rw [sub_sub_cancel_left,mul_comm]
    exact V.nonunits.neg_mem (mul_nonunit V hb hi)
  have eq' : p.eval 0 = ∏ A : Rep k, (1-x⁻¹*j (frac A.mat z)) := hj ▸ ep z hz
  refine ⟨p,hd,?_,?_,ep⟩
  · rw [eq']
    exact Finset.prod_ne_zero_iff.mpr fun A _ => (hunit A).1
  rw [eq',←Finset.prod_inv_distrib]
  exact V.toSubring.prod_mem fun A _ => (hunit A).2

/-- Inverting a kth-power asymptotic by a determinant-k correspondence. -/
theorem near_power (hk : 0 < k) (hx : X ∉ V) (ht : t ≠ 0) (hs : X/t ∈ V)
    (hu : X*(x/t^k-1) ∈ V) :
    ∃ y, Correspondence k x y ∧ X*(y/t-1)^powerIndex k ∈ V := by
  have hX₀ : X ≠ 0 := fun h => hx (h ▸ V.zero_mem)
  have ht' : t ∉ V := fun h => hx (by simpa only [div_mul_cancel₀ _ ht] using V.toSubring.mul_mem hs h)
  have hi := V.nonunits_subset (V.inv_mem_nonunits_iff.mpr (.inr ht'))
  let c := x/t^k
  have hc : c-1 ∈ V.nonunits := by
    rw [show c-1 = X*(c-1)*X⁻¹ by field_simp]
    exact mul_nonunit V hu (V.inv_mem_nonunits_iff.mpr (.inr hx))
  have hc' : c ∈ V := by simpa using V.toSubring.add_mem (V.nonunits_subset hc) V.one_mem
  obtain ⟨hc₀,hc''⟩ := unit_of_close V hc
  have he : x = c*t^k := (div_mul_cancel₀ _ (pow_ne_zero _ ht)).symm
  have hx₀ : x ≠ 0 := by rw [he];exact mul_ne_zero hc₀ (pow_ne_zero _ ht)
  have hx' : x ∉ V := by
    intro h
    apply ht'
    rw [show t = c⁻¹*x*t⁻¹^(k-1) by rw [he,inv_mul_cancel_left₀ hc₀,inv_pow_sub₀ ht hk];field_simp;simp]
    exact V.toSubring.mul_mem (V.toSubring.mul_mem hc'' h) (V.toSubring.pow_mem hi _)
  obtain ⟨p,hp,h₀,hi₀,ep⟩ := fixed_product V hk hx'
  obtain ⟨z,hz,ez⟩ := HeckeLift.exists_value t
  have ej : J z = t-768 := eq_sub_iff_add_eq.mpr ez
  let f := powerProduct k (fun w => c*j w^k) 1
  have ev : p.eval (J z) = f z / x^Fintype.card (Rep k) := by
    rw [ep z hz]
    unfold f powerProduct
    rw [←Finset.card_univ,←Finset.prod_const,←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro A _
    dsimp only
    rw [show j z = t from ez,←he]
    field_simp
  have hh : X*p.eval (t-768) ∈ V := by
    have h := variable_value V hk hz ez ht hi hs hc' hu
    rw [←ej,ev,he,mul_pow,←pow_mul]
    rw [show X * (f z / (c ^ Fintype.card (Rep k) * t ^ (k*Fintype.card (Rep k)))) =
      (X*f z/t^powerIndex k)*c⁻¹^Fintype.card (Rep k) by unfold powerIndex;rw [inv_pow];ring]
    exact V.toSubring.mul_mem h (V.toSubring.pow_mem hc'' _)
  obtain ⟨r,hr,hb⟩ := pole_root V hp hx h₀ (show X*(p.eval (t-768)/p.eval 0) ∈ V by
    rw [←mul_div_assoc];exact V.toSubring.mul_mem hh hi₀)
  obtain ⟨w,hw,ew⟩ := HeckeLift.exists_value (r+768)
  have ew' : J w = r := add_right_cancel ew
  rw [←ew',ep w hw,powerProduct] at hr
  obtain ⟨A,_,ha⟩ := Finset.prod_eq_zero_iff.mp hr
  have ha' : j (frac A.mat w) = x := by
    have h := sub_eq_zero.mp ha
    apply (mul_left_cancel₀ (inv_ne_zero hx₀))
    rw [inv_mul_cancel₀ hx₀]
    exact h.symm
  refine ⟨r+768,Node.correspondence_symm hk ⟨w,hw,ew,A.mat,A.det,ha'⟩,?_⟩
  have ht'' : t-768 ≠ 0 := fun e => ht' ((sub_eq_zero.mp e).symm ▸ natCast_mem V.toSubring 768)
  have hm : (t-768)/t ∈ V := by
    rw [sub_div,div_self ht]
    exact V.toSubring.sub_mem V.one_mem (V.toSubring.mul_mem (natCast_mem V.toSubring 768) hi)
  rw [show (r+768)/t-1 = (r-(t-768))/(t-768)*((t-768)/t) by field_simp;ring,mul_pow,←mul_assoc]
  exact V.toSubring.mul_mem hb (V.toSubring.pow_mem hm _)

end
end ZilberPink.Legendre.ModularValuation

/-! All the weighted coordinates have a common approximate Hecke image at a pole. -/

namespace ZilberPink.Legendre.ModularValuation

noncomputable section

theorem weighted_pole_root {d : ℕ} {den : ℤ} (hden : den ≠ 0) (P : WeightedPoly d)
    (V : ValuationSubring ℂ) {X : ℂ} (hx : X ∉ V) :
    ∃ y, CM.Correspondence P.m (P.value den X) y ∧ X*((den:ℂ)*y/X^(d+1)-1)^powerIndex P.m ∈ V := by
  have hx₀ : X ≠ 0 := fun e => hx (e ▸ V.zero_mem)
  have hi := V.nonunits_subset (V.inv_mem_nonunits_iff.mpr (.inr hx))
  have hd : (den:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hden
  let t := X^(d+1)/(den:ℂ)
  have ht : t ≠ 0 := div_ne_zero (pow_ne_zero _ hx₀) hd
  have hs : X/t ∈ V := by
    rw [show X/t = (den:ℂ)*X⁻¹^d by unfold t;rw [pow_succ,inv_pow];field_simp]
    exact V.toSubring.mul_mem (intCast_mem V.toSubring den) (V.toSubring.pow_mem hi _)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos (Nat.succ_pos d) P.pos).ne'
  obtain ⟨c,hc,he⟩ := IncidenceCount.monic_at_pole V hx P.monic (P.degree.trans hn)
  have h : X*(P.value den X/t^P.m-1) ∈ V := by
    rw [show X*(P.value den X/t^P.m-1) = c by
      unfold WeightedPoly.value modularValue t
      rw [Int.cast_pow,div_pow,div_div_div_cancel_right₀ (pow_ne_zero _ hd),←pow_mul,hn,he,pow_succ]
      field_simp
      ring]
    exact hc
  obtain ⟨y,hy,he⟩ := near_power V P.pos hx ht hs h
  refine ⟨y,hy,?_⟩
  rwa [show (den:ℂ)*y/X^(d+1) = y/t by unfold t;field_simp]

end
end ZilberPink.Legendre.ModularValuation

/-! Two approximations to the same pole are relatively close.
No degree estimate on the auxiliary modular values is required. -/

namespace ZilberPink.Legendre.ModularValuation

open CM
noncomputable section

variable (V : ValuationSubring ℂ) {t a b x y : ℂ} {m n : ℕ}

private theorem small_power (ht : t ∉ V) (ha : t*a^m ∈ V) : a ∈ V.nonunits := by
  by_contra h
  rw [V.mem_nonunits_iff_or,not_or,not_not] at h
  apply ht
  have hh := V.toSubring.mul_mem ha (V.toSubring.pow_mem h.2 m)
  rwa [mul_assoc,←mul_pow,mul_inv_cancel₀ h.1,one_pow,mul_one] at hh

private theorem small_difference (ht : t ∉ V) (ha : t*a^m ∈ V) (hb : t*b^n ∈ V) :
    t*(b-a)^(m+n) ∈ V := by
  have hA := V.toSubring.mul_mem ha (V.toSubring.pow_mem (V.nonunits_subset (small_power V ht ha)) n)
  have hB := V.toSubring.mul_mem hb (V.toSubring.pow_mem (V.nonunits_subset (small_power V ht hb)) m)
  rw [mul_assoc,←pow_add] at hA
  rw [mul_assoc,←pow_add,add_comm n m] at hB
  by_cases ha₀ : a = 0
  · rwa [ha₀,sub_zero]
  by_cases hu : b/a ∈ V
  · rw [show b-a = a*(b/a-1) by field_simp,mul_pow,←mul_assoc]
    exact V.toSubring.mul_mem hA (V.toSubring.pow_mem (V.toSubring.sub_mem hu V.one_mem) _)
  have hb₀ : b ≠ 0 := fun e => hu (by rw [e,zero_div];exact V.zero_mem)
  have hv : a/b ∈ V := by
    rw [←inv_div]
    exact V.nonunits_subset (V.inv_mem_nonunits_iff.mpr (.inr hu))
  rw [show b-a = b*(1-a/b) by field_simp,mul_pow,←mul_assoc]
  exact V.toSubring.mul_mem hB (V.toSubring.pow_mem (V.toSubring.sub_mem V.one_mem hv) _)

theorem root_difference {d : ℕ} {den : ℤ} (hden : den ≠ 0) (ht : t ∉ V)
    (hx : t*((den:ℂ)*x/t^(d+1)-1)^m ∈ V) (hy : t*((den:ℂ)*y/t^(d+1)-1)^n ∈ V) :
    x ∉ V ∧ (y-x)/x ∈ V.nonunits ∧ t*((y-x)/x)^(m+n) ∈ V := by
  let c := (den:ℂ)/t^(d+1)
  have ht₀ : t ≠ 0 := fun h => ht (h ▸ V.zero_mem)
  have hc₀ : c ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hden) (pow_ne_zero _ ht₀)
  have ht' := V.inv_mem_nonunits_iff.mpr (.inr ht)
  have hc : c ∈ V.nonunits := by
    unfold c
    rw [div_eq_mul_inv,←inv_pow,pow_succ,←mul_assoc]
    exact mul_nonunit V (V.toSubring.mul_mem (intCast_mem V.toSubring den) (V.toSubring.pow_mem (V.nonunits_subset ht') _)) ht'
  rw [mul_div_right_comm] at hx hy
  have hu : c*x ∉ V.nonunits := by
    intro h
    have he := V.nonunits.sub_mem h (small_power V ht hx)
    change c*x-(c*x-1) ∈ V.nonunits at he
    simp [V.mem_nonunits_iff_or,V.one_mem] at he
  have hy' : x ∉ V := fun h => hu (by rw [mul_comm];exact mul_nonunit V h hc)
  rw [V.mem_nonunits_iff_or,not_or,not_not] at hu
  have h : t*((y-x)/x)^(m+n) ∈ V := by
    rw [show (y-x)/x = ((c*y-1)-(c*x-1))*(c*x)⁻¹ by
      rw [sub_sub_sub_cancel_right,←mul_sub,←div_eq_mul_inv,mul_div_mul_left _ _ hc₀],mul_pow,←mul_assoc]
    exact V.toSubring.mul_mem (small_difference V ht hx hy) (V.toSubring.pow_mem hu.2 _)
  exact ⟨hy',small_power V ht h,h⟩

/-- Transfer the local ramification lower bound to the parameter. -/
theorem power_degree_bound {u : ℂ} {p k M : ℕ} (hp : p.Prime) (hp' : (p:ℂ) ∈ V.nonunits)
    (hM : 0 < M) (ht : t ∉ V) (hu : u ≠ 0) (hv : t*u^M ∈ V) (hr : (p:ℂ)/u^k ∈ V)
    (hm : 0 < m) (hi : IsIntegral ℤ ((m:ℂ)*t)) :
    k ≤ M*((minpoly ℚ ((m:ℂ)*t)).natDegree+1) := by
  have ht₀ : t ≠ 0 := fun h => ht (h ▸ V.zero_mem)
  have hh : (p:ℂ)/t⁻¹^(k/M) ∈ V := by
    have he : (p:ℂ)/t⁻¹^(k/M) = (p:ℂ)/u^k*((t*u^M)^(k/M)*u^(k%M)) := by
      rw [inv_pow,div_inv_eq_mul,mul_pow,←pow_mul,mul_assoc (t^(k/M)),←pow_add,Nat.div_add_mod]
      field_simp
    rw [he]
    exact V.toSubring.mul_mem hr (V.toSubring.mul_mem (V.toSubring.pow_mem hv _)
      (V.toSubring.pow_mem (V.nonunits_subset (small_power V ht hv)) _))
  have hj := hi.tower_top (A:=ℚ)
  let K := IntermediateField.adjoin ℚ {(m:ℂ)*t}
  letI := IntermediateField.adjoin.finiteDimensional hj
  have htk : t ∈ K := by
    have hh := K.mul_mem (K.inv_mem (natCast_mem K m)) (IntermediateField.mem_adjoin_simple_self ℚ ((m:ℂ)*t))
    simpa only [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne' : (m:ℂ) ≠ 0)] using hh
  have hi' := K.inv_mem htk
  have ha : IsIntegral ℚ t⁻¹ := (IsIntegral.of_finite ℚ (⟨t⁻¹,hi'⟩:K)).map K.val
  have hl := IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.mpr hi')
  rw [IntermediateField.adjoin.finrank ha,show Module.finrank ℚ K = _ from IntermediateField.adjoin.finrank hj] at hl
  have he := (degree_of_local V hp hp' (inv_ne_zero ht₀) (V.inv_mem_nonunits_iff.mpr (.inr ht)) hh ha).trans hl
  rw [mul_comm]
  exact ((Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_of_le he)).le

end
end ZilberPink.Legendre.ModularValuation

/-!
# Clearing a denominator with one correspondence

Discard the finitely many parameters accounted for by small determinants.
Above a pole, take Hecke neighbors with the same pole order. Their
relative difference controls the original parameter at each finite place.
-/

namespace ZilberPink.Legendre.ModularValuation

open CM
noncomputable section

variable {d : ℕ}

def lossPower (P Q : WeightedPoly d) : ℕ := powerIndex P.m + powerIndex Q.m

theorem lossPower_pos (P Q : WeightedPoly d) : 0 < lossPower P Q :=
  Nat.add_pos_left (powerIndex_pos P.pos) _

def poleCost (P Q : WeightedPoly d) := P.m*Q.m*(16*(lossPower P Q)^2)

variable {den : ℤ} (hd : den ≠ 0) {P Q : WeightedPoly d} {t : ℂ} {N : ℕ}
  (hl : P.m*Q.m < N) (h : Correspondence N (P.value den t) (Q.value den t))
  (hm : ∀ L, 0 < L → Correspondence L (P.value den t) (Q.value den t) → N ≤ L)
include hd hl hm

theorem root_pair (V : ValuationSubring ℂ) (ht : t ∉ V) :
    ∃ x y : ℂ, Correspondence P.m (P.value den t) x ∧ Correspondence Q.m (Q.value den t) y ∧
      x ≠ y ∧ x ∉ V ∧ (y-x)/x ∈ V.nonunits ∧ t*((y-x)/x)^(lossPower P Q) ∈ V := by
  obtain ⟨x,hx,hx'⟩ := weighted_pole_root hd P V ht
  obtain ⟨y,hy,hy'⟩ := weighted_pole_root hd Q V ht
  have hn : x ≠ y := by
    rintro rfl
    exact hl.not_ge (hm _ (Nat.mul_pos P.pos Q.pos) (CM.compose P.pos Q.pos hx (Node.correspondence_symm Q.pos hy)))
  exact ⟨x,y,hx,hy,hn,root_difference V hd ht hx' hy'⟩

include h

theorem weighted_denominator : IsIntegral ℤ ((↑((P.m*Q.m*N)^(lossPower P Q)):ℂ)*t) := by
  let B := P.m*Q.m*N
  let M := lossPower P Q
  change (↑(B^M):ℂ)*t ∈ O.toSubring
  by_contra hh
  obtain ⟨V,_,hv⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hh
  have ht : t ∉ V := fun k => hv (V.toSubring.mul_mem (natCast_mem V.toSubring _) k)
  obtain ⟨x,y,hx,hy,hn,hv',_,hu⟩ := root_pair hd hl hm V ht
  have hN : 0 < N := (Nat.zero_le _).trans_lt hl
  have hB : 0 < B := Nat.mul_pos (Nat.mul_pos P.pos Q.pos) hN
  let u := (y-x)/x
  have hu₀ : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hn.symm) (fun e => hv' (e ▸ V.zero_mem))
  have hr := determinant_gap V hB (linked P.pos Q.pos hN hx hy h) hn hv'
  have he : (↑(B^M):ℂ)*t = ((B:ℂ)/u)^M*(t*u^M) := by rw [Nat.cast_pow,div_pow];field_simp
  rw [he] at hv
  exact hv (V.toSubring.mul_mem (V.toSubring.pow_mem hr _) hu)

theorem weighted_pole_bound (ht : ¬IsIntegral ℤ t) {m : ℕ} (hp : 0 < m) (hi : IsIntegral ℤ ((m:ℂ)*t)) :
    N ≤ poleCost P Q * (minpoly ℚ ((m:ℂ)*t)).natDegree^2 := by
  classical
  obtain ⟨V,_,hv⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (show t ∉ O.toSubring from ht)
  obtain ⟨x,y,hx,hy,hn,hv',hu,hr⟩ := root_pair hd hl hm V hv
  have hN : 0 < N := (Nat.zero_le _).trans_lt hl
  have hPQ := Nat.mul_pos P.pos Q.pos
  have hxy : ∃ n, 0 < n ∧ Correspondence n x y :=
    ⟨_,Nat.mul_pos hPQ hN,linked P.pos Q.pos hN hx hy h⟩
  obtain ⟨hL,he⟩ := Nat.find_spec hxy
  have hb := hm _ (Nat.mul_pos hPQ hL)
    (linked P.pos Q.pos hL (Node.correspondence_symm P.pos hx) (Node.correspondence_symm Q.pos hy) he)
  obtain ⟨p,a,hpr,hpr',ha,hf,hh⟩ := close_support V hL he (fun k hk he => Nat.find_min' hxy ⟨hk,he⟩) hn hv' hu
  have hu₀ : (y-x)/x ≠ 0 := div_ne_zero (sub_ne_zero.mpr hn.symm) (fun e => hv' (e ▸ V.zero_mem))
  have ht' := power_degree_bound V hpr hpr' (lossPower_pos P Q) hv hu₀ hr hh hp hi
  let D := (minpoly ℚ ((m:ℂ)*t)).natDegree
  have hD : 0 < D := minpoly.natDegree_pos (hi.tower_top (A:=ℚ))
  rw [hf] at hb
  calc
    _ ≤ P.m*Q.m*(p^a)^2 := hb
    _ ≤ P.m*Q.m*(4*(lossPower P Q*(D+1))^2) := Nat.mul_le_mul_left _ (square_bound hpr ha ht')
    _ ≤ P.m*Q.m*(4*(lossPower P Q*(2*D))^2) := by gcongr;omega
    _ = _ := by unfold D poleCost;ring

end
end ZilberPink.Legendre.ModularValuation
