import ZilberPink.ACAForm
import ZilberPink.ACDUpper

/-!
# Logarithmic sector coordinates

The disk parameter is exp(-t). Each coordinate is a quotient
of two polynomials in t with holomorphic disk coefficients.
-/

namespace ZilberPink.Coordinates.SectorPlot

open Set Filter
open scoped Topology
noncomputable section
variable {m s : ℕ}

abbrev Data (m s : ℕ) := Fin (m+1) → Fin s → ℂ → ℂ

def row (B : Data m s) (i : Fin (m+1)) (t : ℂ) : ℂ :=
  ∑ j : Fin s, t^j.val * B i j (Complex.exp (-t))

def value (B : Data m s) (t : ℂ) (i : Fin m) : ℂ :=
  row B i.succ t / row B 0 t

def sector (C L : ℝ) : Set ℂ := {t | |t.im| ≤ C ∧ L ≤ t.re}

end
end ZilberPink.Coordinates.SectorPlot

/-!
# Analytic continuation of logarithmic rational functions

On a right half-plane we can transfer identities on a small
neighborhood to a sector extending to infinity. Frequently
vanishing logarithmic polynomials have zero coefficient germs.
-/

namespace ZilberPink.Coordinates.SectorPlot

open Filter Set LogPolynomial
open scoped Topology
noncomputable section

def half (b : ℝ) : Set ℂ := {t | b < t.re}

theorem open_half (b : ℝ) : IsOpen (half b) :=
  isOpen_lt continuous_const Complex.continuous_re

theorem connected_half (b : ℝ) : IsPreconnected (half b) :=
  (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear b).isPreconnected

def tail (C : ℝ) : Filter ℂ where
  sets := {S | ∃ L, sector C L ⊆ S}
  univ_sets := ⟨0,subset_univ _⟩
  sets_of_superset := fun ⟨b,hb⟩ h => ⟨b,hb.trans h⟩
  inter_sets := fun ⟨b,hb⟩ ⟨c,hc⟩ => ⟨max b c,fun _ hx =>
    ⟨hb ⟨hx.1,(le_max_left _ _).trans hx.2⟩,hc ⟨hx.1,(le_max_right _ _).trans hx.2⟩⟩⟩

theorem eventually_half (b C : ℝ) : ∀ᶠ t in tail C, t ∈ half b :=
  ⟨b+1,fun _ h => (lt_add_one _).trans_le h.2⟩

theorem neBot_tail (C : ℝ) (hC : 0 ≤ C) : (tail C).NeBot := by
  refine neBot_iff.mpr fun h => ?_
  have he : ∅ ∈ tail C := by rw [h]; simp
  obtain ⟨L,hL⟩ := he
  exact hL (show (L:ℂ) ∈ sector C L from ⟨by simpa using hC,le_rfl⟩)

def parameter (t : ℂ) := Complex.exp (-t)

theorem analytic_parameter (t : ℂ) : AnalyticAt ℂ parameter t := analyticAt_id.neg.cexp

theorem eventually_parameter {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), P z) :
    ∃ b, ∀ t ∈ half b, P (parameter t) := by
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨-Real.log ε,fun t ht => hε ?_ (Complex.exp_ne_zero _)⟩
  rw [Metric.mem_ball,dist_zero_right,parameter,Complex.norm_exp,Complex.neg_re,←Real.exp_log he,
    Real.exp_lt_exp]
  exact neg_lt.mp ht

theorem growth (C : ℝ) : Growth (tail C) parameter id := by
  have hz : Tendsto parameter (tail C) (𝓝 0) := by
    intro U hU
    obtain ⟨b,hb⟩ := eventually_parameter (P:=(· ∈ U)) (nhdsWithin_le_nhds hU)
    exact (eventually_half b C).mono hb
  have h : Growth (tail C) parameter (fun t => -t) := Growth.of_log hz (C:=C)
    (Eventually.of_forall fun _ => rfl) ⟨0,fun _ ht => by simpa using ht.1⟩
  simpa only [neg_one_mul,neg_neg] using h.scale (neg_ne_zero.mpr one_ne_zero)

structure Expression (b : ℝ) (f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f (half b)
  form : ∃ p : Polynomial coefficients, ∀ t, evaluate (parameter t) t p = f t

namespace Expression
variable {b C : ℝ} {f g : ℂ → ℂ}

theorem const (a : ℂ) : Expression b (fun _ => a) :=
  ⟨fun _ _ => analyticAt_const,Polynomial.C ⟨fun _ => a,analyticAt_const⟩,
    fun _ => Polynomial.eval₂_C ..⟩

theorem mul (hf : Expression b f) (hg : Expression b g) : Expression b (fun t => f t*g t) := by
  obtain ⟨p,hp⟩ := hf.form
  obtain ⟨q,hq⟩ := hg.form
  exact ⟨fun t ht => (hf.analytic t ht).mul (hg.analytic t ht),p*q,fun _ => by rw [map_mul,hp,hq]⟩

theorem add (hf : Expression b f) (hg : Expression b g) : Expression b (fun t => f t+g t) := by
  obtain ⟨p,hp⟩ := hf.form
  obtain ⟨q,hq⟩ := hg.form
  exact ⟨fun t ht => (hf.analytic t ht).add (hg.analytic t ht),p+q,fun _ => by rw [map_add,hp,hq]⟩

theorem prod {I : Type} (A : Finset I) {f : I → ℂ → ℂ}
    (h : ∀ i, Expression b (f i)) : Expression b (fun t => ∏ i ∈ A, f i t) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using const (b:=b) 1
  | @insert i S hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

theorem zero (h : Expression b f) (hz : ∃ᶠ t in tail C, f t = 0) :
    ∀ t ∈ half b, f t = 0 := by
  obtain ⟨p,hp⟩ := h.form
  have hf : Form (fun x z => evaluate x z p) := ⟨p,fun _ _ => rfl⟩
  have hv := hf.eventually_zero (growth C) (hz.mono fun t ht => (hp t).trans ht)
  obtain ⟨d,hd⟩ := eventually_parameter (nhdsWithin_le_nhds hv)
  let t : ℂ := ↑(max d b + 1)
  have ht : t ∈ half b := (le_max_right d b).trans_lt (lt_add_one _)
  have ht' : t ∈ half d := (le_max_left d b).trans_lt (lt_add_one _)
  have he : f =ᶠ[𝓝 t] 0 := ((open_half d).eventually_mem ht').mono fun u hu =>
    (hp u).symm.trans (hd u hu u)
  exact h.analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero (connected_half b) ht he

theorem nonzero {t : ℂ} (h : Expression b f) (ht : t ∈ half b) (hn : f t ≠ 0) (C : ℝ) :
    ∀ᶠ u in tail C, f u ≠ 0 := by
  by_contra hz
  exact hn (h.zero hz t ht)

end Expression

def Regular (b : ℝ) (c : ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ p q : ℂ → ℂ, Expression b p ∧ Expression b q ∧ q c ≠ 0 ∧
    ∀ t, q t ≠ 0 → f t * q t = p t

namespace Regular
variable {b C : ℝ} {c : ℂ} {f g : ℂ → ℂ}

theorem expression (h : Expression b f) : Regular b c f :=
  ⟨f,fun _ => 1,h,Expression.const 1,one_ne_zero,fun _ _ => mul_one _⟩

theorem const (a : ℂ) : Regular b c (fun _ => a) := expression (Expression.const a)

theorem add (hf : Regular b c f) (hg : Regular b c g) : Regular b c (fun t => f t+g t) := by
  obtain ⟨p,q,hp,hq,hn,he⟩ := hf
  obtain ⟨u,v,hu,hv,hm,he'⟩ := hg
  refine ⟨_,_,(hp.mul hv).add (hu.mul hq),hq.mul hv,mul_ne_zero hn hm,fun t ht => ?_⟩
  dsimp only
  rw [←he t (left_ne_zero_of_mul ht),←he' t (right_ne_zero_of_mul ht)]
  ring

theorem mul (hf : Regular b c f) (hg : Regular b c g) : Regular b c (fun t => f t*g t) := by
  obtain ⟨p,q,hp,hq,hn,he⟩ := hf
  obtain ⟨u,v,hu,hv,hm,he'⟩ := hg
  refine ⟨_,_,hp.mul hu,hq.mul hv,mul_ne_zero hn hm,fun t ht => ?_⟩
  dsimp only
  rw [←he t (left_ne_zero_of_mul ht),←he' t (right_ne_zero_of_mul ht)]
  ring

theorem inv (hf : Regular b c f) (h : f c ≠ 0) : Regular b c (fun t => (f t)⁻¹) := by
  obtain ⟨p,q,hp,hq,hn,he⟩ := hf
  have hm : p c ≠ 0 := (he c hn) ▸ mul_ne_zero h hn
  refine ⟨_,_,hq.mul hq,hp.mul hq,mul_ne_zero hm hn,fun t ht => ?_⟩
  have h' : p t ≠ 0 := left_ne_zero_of_mul ht
  rw [←he t (right_ne_zero_of_mul ht)] at h'
  dsimp only
  rw [←he t (right_ne_zero_of_mul ht),mul_assoc,inv_mul_cancel_left₀ (left_ne_zero_of_mul h')]

theorem sum {I : Type} (s : Finset I) {u : I → ℂ → ℂ} (h : ∀ i, Regular b c (u i)) :
    Regular b c (fun t => ∑ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (b:=b) (c:=c) 0
  | @insert i S hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem prod {I : Type} (s : Finset I) {u : I → ℂ → ℂ} (h : ∀ i, Regular b c (u i)) :
    Regular b c (fun t => ∏ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (b:=b) (c:=c) 1
  | @insert i S hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

theorem polynomial {I : Type} (p : MvPolynomial I ℂ) {u : ℂ → I → ℂ}
    (h : ∀ i, Regular b c (fun t => u t i)) : Regular b c (fun t => MvPolynomial.eval (u t) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using const (b:=b) (c:=c) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (h i)

theorem nonzero (h : Regular b c f) (hc : c ∈ half b) (hn : f c ≠ 0) (C : ℝ) :
    ∀ᶠ t in tail C, f t ≠ 0 := by
  obtain ⟨p,q,hp,hq,h',he⟩ := h
  have hh : p c ≠ 0 := (he c h') ▸ mul_ne_zero hn h'
  filter_upwards [hq.nonzero hc h' C,hp.nonzero hc hh C] with t h₁ h₂
  rw [←he t h₁] at h₂
  exact left_ne_zero_of_mul h₂

theorem zero_of_near (h : Regular b c f) (hc : c ∈ half b) (hz : ∀ᶠ t in 𝓝 c, f t = 0) (C : ℝ) :
    ∀ᶠ t in tail C, f t = 0 := by
  obtain ⟨p,q,hp,hq,h',he⟩ := h
  have hh : p =ᶠ[𝓝 c] 0 := by
    filter_upwards [hz,(hq.analytic c hc).continuousAt.eventually_ne h'] with t h₁ h₂
    rw [←he t h₂,h₁,zero_mul];rfl
  have hp' := hp.analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero (connected_half b) hc hh
  filter_upwards [eventually_half b C,hq.nonzero hc h' C] with t ht hn
  exact (mul_eq_zero.mp ((he t hn).trans (hp' ht))).resolve_right hn

theorem zero_of_tail (h : Regular b c f) (hc : c ∈ half b) (hz : ∃ᶠ t in tail C, f t = 0) :
    ∀ᶠ t in 𝓝 c, f t = 0 := by
  obtain ⟨p,q,hp,hq,h',he⟩ := h
  have hh : ∃ᶠ t in tail C, p t = 0 := (hz.and_eventually (hq.nonzero hc h' C)).mono
    fun t ht => by rw [←he t ht.2,ht.1,zero_mul]
  filter_upwards [(open_half b).eventually_mem hc,(hq.analytic c hc).continuousAt.eventually_ne h'] with t ht hn
  exact (mul_eq_zero.mp ((he t hn).trans (hp.zero hh t ht))).resolve_right hn

end Regular
end
end ZilberPink.Coordinates.SectorPlot

namespace ZilberPink.Coordinates.SectorPlot
open Filter Set LogPolynomial
open scoped Topology
noncomputable section
variable {m : ℕ} {b : ℝ} {c : ℂ}

theorem Expression.sum {I : Type} (A : Finset I) {u : I → ℂ → ℂ}
    (h : ∀ i, Expression b (u i)) : Expression b (fun t => ∑ i ∈ A, u i t) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using const (b:=b) 0
  | @insert i S hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

/-- A finite family of logarithmic polynomials is holomorphic
on one common right half-plane. -/
theorem expressions {I : Type} [Fintype I] {f : I → ℂ → ℂ → ℂ}
    (h : ∀ i, Form (f i)) : ∃ b, ∀ i, Expression b (fun t => f i (parameter t) t) := by
  choose p hp using h
  have ha (i : I) : ∀ᶠ u in 𝓝 0, ∀ j : Fin ((p i).natDegree+1), AnalyticAt ℂ ((p i).coeff j).val u :=
    eventually_all.mpr fun j => ((p i).coeff j).property.eventually_analyticAt
  obtain ⟨b,hb⟩ := eventually_parameter (nhdsWithin_le_nhds (eventually_all.mpr ha))
  refine ⟨b,fun i => ⟨fun t ht => ?_,p i,fun t => hp i _ _⟩⟩
  have he (t) : f i (parameter t) t =
      ∑ j : Fin ((p i).natDegree+1), ((p i).coeff j).val (parameter t) * t^j.val := by
    rw [←hp]
    unfold evaluate
    change Polynomial.eval₂ _ t (p i) = _
    rw [Polynomial.eval₂_eq_sum_range,←Fin.sum_univ_eq_sum_range]
    rfl
  simp only [he]
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    ((hb t ht i j).comp (analytic_parameter t)).fun_mul (analyticAt_id.pow _)

/-- The resulting quotient admits the same regular calculus, so
polynomial families in the sector coordinates have a common
denominator as well. -/
theorem value_regular {s : ℕ} {B : Data m s} (h : ∀ i j, AnalyticAt ℂ (B i j) 0)
    (hn : ∀ᶠ t in tail 0, row B 0 t ≠ 0) :
    ∃ (b : ℝ) (c : ℂ), c ∈ half b ∧ ∀ i, Regular b c (fun t => value B t i) := by
  let F := fun i z (t:ℂ) => ∑ j : Fin s, t^j.val * B i j z
  have hf (i) : Form (F i) := Form.sum _ fun j => (Form.arg.pow _).mul (Form.of_analytic (h i j))
  obtain ⟨b,hb⟩ := expressions hf
  letI := neBot_tail 0 le_rfl
  obtain ⟨c,hc,hc'⟩ := ((eventually_half b 0).and hn).exists
  have hh (i) : Regular b c (row B i) := Regular.expression (hb i)
  refine ⟨b,c,hc,fun i => ?_⟩
  simpa only [value,div_eq_mul_inv] using (hh i.succ).mul ((hh 0).inv hc')

private theorem expand_rows {f : Fin (m+1) → ℂ → ℂ} (h : ∀ i, Expression b (f i)) :
    ∃ (s : ℕ) (B : Data m s), (∀ i j, AnalyticAt ℂ (B i j) 0) ∧
      ∀ i t, row B i t = f i t := by
  choose p hp using fun i => (h i).form
  obtain ⟨n,hn⟩ := Finite.exists_le (fun i => (p i).natDegree)
  refine ⟨n+1,fun i j => ((p i).coeff j.val).val,fun i j => ((p i).coeff j.val).property,fun i t => ?_⟩
  rw [←hp]
  unfold row evaluate
  change _ = Polynomial.eval₂ _ t (p i)
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hn i)),←Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Use one denominator even if different coordinates require
different charts in the rational calculation. -/
theorem rows {f : ℂ → Fin m → ℂ} (hc : c ∈ half b) (h : ∀ i, Regular b c (fun t => f t i)) :
    ∃ (s : ℕ) (B : Data m s), (∀ i j, AnalyticAt ℂ (B i j) 0) ∧
      ∀ C, ∀ᶠ t in tail C, row B 0 t ≠ 0 ∧ value B t = f t := by
  choose p q hp hq hn he using h
  let Q := fun t => ∏ i, q i t
  let P := fun i t => p i t * ∏ j ∈ Finset.univ.erase i, q j t
  have hQ : Expression b Q := Expression.prod _ hq
  have hP (i) : Expression b (P i) := (hp i).mul (Expression.prod _ hq)
  let U : Fin (m+1) → ℂ → ℂ := Fin.cons Q P
  have hE (i : Fin (m+1)) : Expression b (U i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hQ
    · exact hP _
  obtain ⟨s,B,hB,hb⟩ := expand_rows hE
  have hv : Q c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hn i
  refine ⟨s,B,hB,fun C => ?_⟩
  filter_upwards [hQ.nonzero hc hv C] with t ht
  have h₀ : row B 0 t = Q t := hb 0 t
  refine ⟨h₀.trans_ne ht,funext fun i => ?_⟩
  rw [value,h₀,hb,show U i.succ = P i from rfl,div_eq_iff ht]
  have hi : q i t ≠ 0 := Finset.prod_ne_zero_iff.mp ht _ (Finset.mem_univ _)
  unfold P Q
  rw [←he i t hi,mul_assoc,Finset.mul_prod_erase _ (fun j => q j t) (Finset.mem_univ i)]

end
end ZilberPink.Coordinates.SectorPlot
