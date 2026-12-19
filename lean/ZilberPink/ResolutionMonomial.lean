import ZilberPink.GenericFilter
import ZilberPink.WeierstrassDefs

/-!
# Holomorphic germs equal to a coordinate monomial times a unit
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section

abbrev Ex (d : ℕ) := Fin d → ℕ
variable {d : ℕ} (a b : Ex d) (x : Vec d)

def mon := ∏ i, x i ^ a i

@[simp] theorem mon_zero : mon (0 : Ex d) x = 1 := by simp [mon]
theorem mon_add : mon (a+b) x = mon a x * mon b x := by simp [mon,pow_add,Finset.prod_mul_distrib]
theorem mon_pow (k : ℕ) : mon (k • a) x = mon a x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul,mon_add,ih,pow_succ]

theorem mon_single (i : Fin d) : mon (Pi.single i 1) x = x i := by
  simp [mon,Pi.single_apply,apply_ite]

theorem mon_ne_iff : mon a x ≠ 0 ↔ ∀ i, a i ≠ 0 → x i ≠ 0 := by
  simp only [mon,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies]
  constructor
  · exact fun h i hi he => h i (by rw [he,zero_pow hi])
  intro h i
  by_cases hi : a i = 0
  · simp [hi]
  exact pow_ne_zero _ (h i hi)

theorem mon_origin (h : a ≠ 0) : mon a 0 = 0 := by
  by_contra hn
  exact h (funext fun i => by_contra fun hi => (mon_ne_iff a 0).mp hn i hi rfl)

theorem analytic_mon : AnalyticAt ℂ (mon a) x :=
  Finset.analyticAt_fun_prod _ fun i _ => (analyticAt_pi_iff.mp analyticAt_id i).fun_pow _

def Form (a : Ex d) (f : Vec d → ℂ) : Prop :=
  ∃ u : Vec d → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ x in 𝓝 0, f x = mon a x * u x

def Normal (f : Vec d → ℂ) : Prop := ∃ a, Form a f

def Simple (f : Vec d → ℂ) : Prop := (∀ᶠ x in 𝓝 0, f x = 0) ∨ Normal f

variable {a b} {f g : Vec d → ℂ}

theorem Form.congr (h : Form a f) (he : f =ᶠ[𝓝 0] g) : Form a g := by
  obtain ⟨u,hu,h₀,hf⟩ := h
  exact ⟨u,hu,h₀,he.symm.trans hf⟩

theorem Form.analytic (h : Form a f) : AnalyticAt ℂ f 0 := by
  obtain ⟨u,hu,_,he⟩ := h
  exact ((analytic_mon a 0).fun_mul hu).congr (EventuallyEq.symm he)

theorem Form.mul (h : Form a f) (hg : Form b g) : Form (a+b) (fun x => f x * g x) := by
  obtain ⟨u,hu,hu',he⟩ := h
  obtain ⟨v,hv,hv',he'⟩ := hg
  refine ⟨_,hu.fun_mul hv,mul_ne_zero hu' hv',?_⟩
  filter_upwards [he,he'] with x hx hx'
  rw [hx,hx',mon_add]
  exact mul_mul_mul_comm _ _ _ _

theorem Form.pow (h : Form a f) (k : ℕ) : Form (k • a) (fun x => f x ^ k) := by
  obtain ⟨u,hu,hu',he⟩ := h
  refine ⟨_,hu.fun_pow k,pow_ne_zero _ hu',?_⟩
  filter_upwards [he] with x hx
  rw [hx,mul_pow,mon_pow]

theorem form_mon (a : Ex d) : Form a (mon a) := ⟨fun _ => 1,analyticAt_const,one_ne_zero,by simp⟩

theorem Normal.unit (hf : AnalyticAt ℂ f 0) (h : f 0 ≠ 0) : Normal f :=
  ⟨0,f,hf,h,by simp⟩

theorem Normal.coordinate (i : Fin d) : Normal (fun x : Vec d => x i) :=
  ⟨Pi.single i 1,(form_mon _).congr (Eventually.of_forall fun x => mon_single x i)⟩

theorem Normal.congr (h : Normal f) (he : f =ᶠ[𝓝 0] g) : Normal g :=
  ⟨h.choose,h.choose_spec.congr he⟩

theorem Normal.mul (h : Normal f) (hg : Normal g) : Normal (fun x => f x * g x) :=
  ⟨_,h.choose_spec.mul hg.choose_spec⟩

theorem Normal.pow (h : Normal f) (k : ℕ) : Normal (fun x => f x ^ k) :=
  ⟨_,h.choose_spec.pow k⟩

theorem Normal.prod {ι : Type} (F : Finset ι) {g : ι → Vec d → ℂ}
    (h : ∀ i ∈ F, Normal (g i)) : Normal (fun x => ∏ i ∈ F, g i x) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using (Normal.unit (d := d) (f := fun _ => 1) analyticAt_const one_ne_zero)
  | insert i F hi ih =>
    simpa only [Finset.prod_insert hi] using (h i (Finset.mem_insert_self ..)).mul
      (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

theorem Normal.mon_comp {n : ℕ} {u : Vec d → Vec n} (h : ∀ i, Normal (fun x => u x i)) (a : Ex n) :
    Normal (mon a ∘ u) := Normal.prod Finset.univ fun i _ => (h i).pow (a i)

end
end ZilberPink.ComplexGerms.Resolution
