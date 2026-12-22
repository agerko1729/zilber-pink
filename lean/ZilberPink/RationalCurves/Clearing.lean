import ZilberPink.RationalCurves.Common
import ZilberPink.RationalCurves.Separate

/-!
# Combining local denominators on the parameter line

Multiplication clears all finite poles with their multiplicities.
At each valuation at least one of the original and inverse parameters
is integral. Using both charts therefore clears the whole first value.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart

open Polynomial
noncomputable section

def budget (K : IntermediateField ℚ ℂ) (N : ℕ) (ε : ℝ) :=
  ((Module.finrank ℚ K : ℝ)*(1+Real.log N))^224 + (N:ℝ)^ε

theorem one_le_budget (K : IntermediateField ℚ ℂ) {N : ℕ} (hn : 0 < N) {ε : ℝ} (he : 0 ≤ ε) :
    1 ≤ budget K N ε :=
  (Real.one_le_rpow (Nat.one_le_cast.mpr hn) he).trans (le_add_of_nonneg_left (by positivity))

theorem budget_extension (K L : IntermediateField ℚ ℂ) {N d : ℕ} (hn : 0 < N)
    (hd : 0 < d) (hl : Module.finrank ℚ L ≤ d * Module.finrank ℚ K) (ε : ℝ) :
    budget L N ε ≤ (d:ℝ)^224 * budget K N ε := by
  have hz : 0 ≤ 1 + Real.log N := by
    have := Real.log_nonneg (Nat.one_le_cast.mpr hn : (1:ℝ) ≤ N)
    positivity
  unfold budget
  rw [mul_add ((d:ℝ)^224),←mul_pow,←mul_assoc]
  apply add_le_add
  · gcongr
    exact_mod_cast hl
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (Nat.one_le_cast.mpr hd))

def SmallInteger (a : ℂ) (u : ℝ) : Prop :=
  a ≠ 0 ∧ IsIntegral ℤ a ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ a‖ ≤ Real.exp u

theorem SmallInteger.mono {a : ℂ} {u v : ℝ} (h : SmallInteger a u) (hu : u ≤ v) :
    SmallInteger a v :=
  ⟨h.1,h.2.1,fun σ => (h.2.2 σ).trans (Real.exp_le_exp.mpr hu)⟩

theorem SmallInteger.mul {a b : ℂ} {u v : ℝ} (h : SmallInteger a u) (h' : SmallInteger b v) :
    SmallInteger (a*b) (u+v) := by
  refine ⟨mul_ne_zero h.1 h'.1,h.2.1.mul h'.2.1,fun σ => ?_⟩
  rw [map_mul,norm_mul,Real.exp_add]
  exact mul_le_mul (h.2.2 σ) (h'.2.2 σ) (norm_nonneg _) (Real.exp_pos _).le

theorem small_nat {n : ℕ} (hn : 0 < n) : SmallInteger (n:ℂ) (Real.log n) := by
  refine ⟨Nat.cast_ne_zero.mpr hn.ne',(integralClosure ℤ ℂ).natCast_mem n,fun σ => ?_⟩
  rw [map_natCast,Complex.norm_natCast,Real.exp_log (Nat.cast_pos.mpr hn)]

def Clearing (f : RationalChart) (ε : ℝ) (x : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (s : K) {N : ℕ},
    0 < N → f.Good s → Correspondence N (f.X s+768) (f.Y s+768) → f.X s+768 ∉ Andre.singular →
      ∃ c, SmallInteger c (C * budget K N ε) ∧ IsIntegral ℤ (c*x s)

variable {f : RationalChart} {ε : ℝ} {u v : ℂ → ℂ}

theorem Clearing.mul (hu : f.Clearing ε u) (hv : f.Clearing ε v) :
    f.Clearing ε (fun s => u s*v s) := by
  obtain ⟨A,hA,hu⟩ := hu
  obtain ⟨B,hB,hv⟩ := hv
  refine ⟨A+B,by positivity,fun K _ s {N} hn hs he ho => ?_⟩
  obtain ⟨a,ha,ha'⟩ := hu K s hn hs he ho
  obtain ⟨b,hb,hb'⟩ := hv K s hn hs he ho
  rw [add_mul]
  exact ⟨a*b,ha.mul hb,by rw [mul_mul_mul_comm];exact ha'.mul hb'⟩

theorem clearing_const (he : 0 ≤ ε) (x : Coeff) : f.Clearing ε (fun _ => (x:ℂ)) := by
  obtain ⟨d,hd,h⟩ := denominator x
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hd : (1:ℝ) ≤ d)
  exact ⟨_,hl,fun K _ _ {_} hn _ _ _ =>
    ⟨_,(small_nat hd).mono (le_mul_of_one_le_right hl (one_le_budget K hn he)),h⟩⟩

theorem Clearing.translate (a : Coeff) (h : (f.translate a).Clearing ε u) :
    f.Clearing ε (fun s => u (s-a)) := by
  obtain ⟨C,hC,h⟩ := h
  let T := IntermediateField.adjoin ℚ {(a:ℂ)}
  have : FiniteDimensional ℚ T :=
    IntermediateField.adjoin.finiteDimensional (mem_algebraicClosure_iff.mp a.property).isIntegral
  refine ⟨C*(Module.finrank ℚ T : ℝ)^224,by positivity,fun K _ s {N} hn hs he ho => ?_⟩
  let L := T ⊔ K
  have : NumberField L := NumberField.of_module_finite ℚ L
  let t : L := ⟨s-a,L.sub_mem ((show K ≤ L from le_sup_right) s.property)
    ((show T ≤ L from le_sup_left) (IntermediateField.mem_adjoin_simple_self ℚ (a:ℂ)))⟩
  obtain ⟨ht,hx,hy,_⟩ := f.translate_values a s
  rw [←hx,←hy] at he
  rw [←hx] at ho
  obtain ⟨b,hb,hb'⟩ := h L t hn (ht.mpr hs) he ho
  rw [mul_assoc]
  exact ⟨b,hb.mono (mul_le_mul_of_nonneg_left
    (budget_extension K L hn Module.finrank_pos (IntermediateField.finrank_sup_le T K) ε) hC),hb'⟩

theorem clearing_inverse (hR : f.R ≠ 0) (he : 0 ≤ ε)
    (h : ∀ a : Coeff, f.R.eval a = 0 → f.Clearing ε (fun s => (s-a)⁻¹)) :
    f.Clearing ε (fun s => (aeval s f.R)⁻¹) := by
  have : IsAlgClosure ℚ Coeff := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsAlgClosed Coeff := IsAlgClosure.isAlgClosed ℚ
  suffices ∀ n : ℕ, ∀ p : Polynomial Coeff, p.natDegree = n → p ∣ f.R →
      f.Clearing ε (fun s => (aeval s p)⁻¹) from this _ _ rfl (dvd_refl _)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hp hd
    by_cases h₀ : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero h₀]
      simp only [aeval_C,←map_inv₀]
      exact clearing_const (f:=f) he ((p.coeff 0)⁻¹)
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p (degree_ne_of_natDegree_ne h₀)
    obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr ha
    have hq : q ≠ 0 := by intro hq; simp [hq] at hd;exact hR hd
    rw [natDegree_mul (X_sub_C_ne_zero a) hq,natDegree_X_sub_C] at hp
    have hl := h a (dvd_iff_isRoot.mp ((dvd_mul_right _ _).trans hd))
    have hr := ih q.natDegree (by omega) q rfl ((dvd_mul_left _ _).trans hd)
    simp only [map_mul,map_sub,aeval_X,aeval_C,mul_inv]
    exact hl.mul hr

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart

open Polynomial
noncomputable section

variable {f : RationalChart} {ε : ℝ}

def DiskClearing (f : RationalChart) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (s : K) {N : ℕ},
    0 < N → f.Good s → Correspondence N (f.X s+768) (f.Y s+768) → f.X s+768 ∉ Andre.singular →
      ∃ c, SmallInteger c (C * budget K N ε) ∧ ∀ V : ValuationSubring ℂ, (s:ℂ) ∈ V → c*f.X s ∈ V

theorem disk_clearing (he : 0 ≤ ε) (h : f.Clearing ε (fun s => (aeval s f.R)⁻¹)) :
    f.DiskClearing ε := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨d,hd,hd'⟩ := disk_integral f.P
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hd : (1:ℝ) ≤ d)
  refine ⟨Real.log d+C,by positivity,fun K _ s {N} hn hs hv ho => ?_⟩
  obtain ⟨c,hc,hc'⟩ := h K s hn hs hv ho
  rw [add_mul]
  refine ⟨d*c,((small_nat hd).mono (le_mul_of_one_le_right hl (one_le_budget K hn he))).mul hc,fun V ht => ?_⟩
  have hx := hd' V.toSubring (fun _ h => DiscPart.integral_mem V h) s ht
  rw [X,div_eq_mul_inv,mul_mul_mul_comm]
  exact V.toSubring.mul_mem hx (DiscPart.integral_mem V hc')

private theorem in_all {x : ℂ} (h : ∀ V : ValuationSubring ℂ, x ∈ V) : IsIntegral ℤ x := by
  change x ∈ (integralClosure ℤ ℂ).toSubring
  by_contra hn
  obtain ⟨V,_,hv⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
  exact hv (h V)

theorem global_clearing (h : f.Valid) (he : 0 ≤ ε)
    (h₁ : f.DiskClearing ε) (h₂ : f.reverse.DiskClearing ε) :
    f.Clearing ε f.X := by
  obtain ⟨A,hA,h₁⟩ := h₁
  obtain ⟨B,hB,h₂⟩ := h₂
  refine ⟨A+B,by positivity,fun K _ s {N} hn hs hv ho => ?_⟩
  obtain ⟨a,ha,ha'⟩ := h₁ K s hn hs hv ho
  rw [add_mul]
  by_cases hz : (s:ℂ) = 0
  · have hb : 0 ≤ B * budget K N ε := mul_nonneg hB (zero_le_one.trans (one_le_budget K hn he))
    exact ⟨a,ha.mono (le_add_of_nonneg_right hb),in_all (fun V => ha' V (hz.symm ▸ V.zero_mem))⟩
  obtain ⟨hr,hx,hy,_⟩ := reverse_values h hz
  rw [←hx,←hy] at hv
  rw [←hx] at ho
  obtain ⟨b,hb,hb'⟩ := h₂ K s⁻¹ hn (hr.mpr hs) hv ho
  change ∀ V : ValuationSubring ℂ, (s:ℂ)⁻¹ ∈ V → b*f.reverse.X (s:ℂ)⁻¹ ∈ V at hb'
  rw [hx] at hb'
  refine ⟨a*b,ha.mul hb,in_all fun V => ?_⟩
  rcases V.mem_or_inv_mem (s:ℂ) with ht|ht
  · rw [mul_right_comm]
    exact V.toSubring.mul_mem (ha' V ht) (DiscPart.integral_mem V hb.2.1)
  rw [mul_assoc]
  exact V.toSubring.mul_mem (DiscPart.integral_mem V ha.2.1) (hb' V ht)

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart

/-!
# A denominator bound on the projective parameter line

Fix an algebraic pair of equal-degree rational maps free of any
fixed Hecke relation. Away from CM, we clear the first invariant
using the degree of a parameter field and the determinant.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart

open Polynomial
noncomputable section

variable {f : RationalChart} {ε : ℝ}

private theorem zero_clearing (h : f.Valid) (hf : f.Free) (he : 0 < ε) (hr : f.R.eval 0 = 0) :
    f.Clearing ε (fun s => s⁻¹) := by
  by_cases ht : f.T.eval 0 = 0
  · obtain ⟨C,hC,h⟩ := f.joint_bound h hf hr ht he
    refine ⟨C,hC,fun K _ s {N} hn hs hc _ => ?_⟩
    obtain ⟨z,hz,hx,A,hA,hy⟩ := hc
    obtain ⟨c,hc,hi,hu,hv⟩ := h hs hn hA hz (add_right_cancel hx.symm) (add_right_cancel hy.symm)
    have hc' : SmallInteger c (C*(N:ℝ)^ε) := ⟨hc,hi,hv⟩
    exact ⟨c,hc'.mono (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hC),hu⟩
  obtain ⟨C,hC,h⟩ := f.separate_finite h hr ht
  refine ⟨C,by positivity,fun K _ s {N} hn hs hc ho => ?_⟩
  obtain ⟨d,hd,hu,hv⟩ := h K s hn hs ho hc
  rw [div_eq_mul_inv] at hv
  exact ⟨d,(small_nat hd).mono (hu.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))),hv⟩

private theorem clear_chart (h : f.Valid) (hf : f.Free) (he : 0 < ε) : f.DiskClearing ε := by
  apply disk_clearing he.le
  apply clearing_inverse h.2.2.1 he.le
  intro a ha
  have hr : (f.translate a).R.eval 0 = 0 := by
    simpa [translate,taylor_apply,eval_comp] using ha
  exact Clearing.translate a (zero_clearing (h.translate a) (hf.translate a) he hr)

theorem small_denominator (h : f.Valid) (hf : f.Free) (he : 0 < ε) :
    ∃ C : ℝ, ∃ e : ℕ, 0 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (s : K) {N : ℕ},
      0 < N → f.Good s → Correspondence N (f.X s+768) (f.Y s+768) → f.X s+768 ∉ Andre.singular →
      ∃ c : ℂ, c ≠ 0 ∧ IsIntegral ℤ c ∧ IsIntegral ℤ (c*f.X s) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ c‖ ≤ Real.exp (C*((Module.finrank ℚ K:ℝ)*(1+Real.log N))^e + C*(N:ℝ)^ε) := by
  obtain ⟨C,hC,h⟩ := global_clearing h he.le (clear_chart h hf he) (clear_chart h.reverse (hf.reverse h) he)
  refine ⟨C,224,hC,fun K _ s {_} hn hs hc ho => ?_⟩
  obtain ⟨c,⟨hc,hi,hv⟩,hu⟩ := h K s hn hs hc ho
  rw [←mul_add]
  exact ⟨c,hc,hi,hu,hv⟩

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart
