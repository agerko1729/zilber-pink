import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.MvPolynomial.Funext
import ZilberPink.Recenter.Equations

/-!
# Arithmetic rational functions in affine space
-/

/-!
## Arithmetic rational functions in affine coordinates

Calculations away from a proper algebraic subset are separated
from equality on an analytic neighborhood.
-/

namespace ZilberPink.Coordinates.Descent
open Filter
open scoped Topology
noncomputable section
variable {d : ℕ} {z : Vec d}

abbrev Poly (d : ℕ) := MvPolynomial (Fin d) (algebraicClosure ℚ ℂ)
abbrev ev (x : Vec d) : Poly d →+* ℂ :=
  MvPolynomial.eval₂Hom (algebraMap _ ℂ) x

theorem analytic_eval (p : Poly d) (x : Vec d) : AnalyticAt ℂ (fun t => ev t p) x :=
  AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p

theorem poly_ext {p q : Poly d} (h : ∀ᶠ t in 𝓝 z, ev t p = ev t q) : p = q := by
  have ht (x : Vec d) : ev x p = ev x q :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun x _ => analytic_eval p x) (fun x _ => analytic_eval q x)
      isPreconnected_univ (Set.mem_univ z) h (Set.mem_univ x)
  apply MvPolynomial.funext
  intro x
  have he := ht (algebraMap (algebraicClosure ℚ ℂ) ℂ ∘ x)
  let ι := algebraMap (algebraicClosure ℚ ℂ) ℂ
  have hz : ev (ι ∘ x) = ι.comp (MvPolynomial.eval x) := by ext <;> simp [ev, ι]
  change ev (ι ∘ x) p = ev (ι ∘ x) q at he
  rw [hz] at he
  exact ι.injective he

/-- The filter of complements of proper arithmetic hypersurfaces. -/
def general (d : ℕ) : Filter (Vec d) where
  sets := {S | ∃ p : Poly d, p ≠ 0 ∧ ∀ x, ev x p ≠ 0 → x ∈ S}
  univ_sets := ⟨1, one_ne_zero, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨p, hp, h⟩ hi
    exact ⟨p, hp, fun x hx => hi (h x hx)⟩
  inter_sets := by
    rintro _ _ ⟨p, hp, h⟩ ⟨q, hq, h'⟩
    refine ⟨p*q, mul_ne_zero hp hq, fun x hx => ?_⟩
    rw [map_mul] at hx
    exact ⟨h x (left_ne_zero_of_mul hx), h' x (right_ne_zero_of_mul hx)⟩

theorem general_ne {p : Poly d} (h : p ≠ 0) : ∀ᶠ t in general d, ev t p ≠ 0 :=
  ⟨p, h, fun _ h => h⟩

theorem general_freq {P : Vec d → Prop} (h : ∀ᶠ t in general d, P t) (a : Vec d) : ∃ᶠ t in 𝓝 a, P t := by
  obtain ⟨p, hp, he⟩ := h
  intro ht
  apply hp
  exact poly_ext (q := 0) (ht.mono fun t h => by rw [map_zero]; exact not_ne_iff.mp (mt (he t) h))

instance : (general d).NeBot :=
  ⟨fun h => (general_freq (P := fun _ => False) (by rw [h]; exact eventually_bot) 0).exists.elim fun _ h => h⟩

theorem general_nhds {P : Vec d → Prop} (h : ∀ᶠ t in general d, P t) :
    ∀ᶠ t in general d, ∀ᶠ u in 𝓝 t, P u := by
  obtain ⟨p, hp, he⟩ := h
  exact ⟨p, hp, fun t ht => ((analytic_eval p t).continuousAt.eventually_ne ht).mono he⟩

theorem general_at {α : Type} [TopologicalSpace α] [T2Space α] {f g : Vec d → α}
    (h : f =ᶠ[general d] g) (hf : ContinuousAt f z) (hg : ContinuousAt g z) : f z = g z := by
  by_contra hn
  exact general_freq h z ((hf.prodMk hg).tendsto.eventually
    ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds hn))

theorem poly_general {p q : Poly d} (he : ∀ᶠ t in general d, ev t p = ev t q) : p = q := by
  obtain ⟨_, h⟩ := (general_nhds he).exists
  exact poly_ext h

/-- A rational function defined away from a proper algebraic subset. -/
def Rational (f : Vec d → ℂ) : Prop :=
  ∃ p q : Poly d, q ≠ 0 ∧ ∀ᶠ t in general d, f t = ev t p / ev t q

namespace Rational
variable {f g : Vec d → ℂ}

theorem congr (hf : Rational f) (h : f =ᶠ[general d] g) : Rational g := by
  obtain ⟨p, q, hq, he⟩ := hf
  exact ⟨p, q, hq, h.symm.trans he⟩

theorem eval (p : Poly d) : Rational (fun t => ev t p) :=
  ⟨p, 1, one_ne_zero, .of_forall fun _ => by rw [map_one, div_one]⟩

theorem zero : Rational (fun _ : Vec d => 0) := (eval (d := d) 0).congr (.of_forall fun _ => map_zero _)

theorem one : Rational (fun _ : Vec d => 1) := (eval (d := d) 1).congr (.of_forall fun _ => map_one _)

theorem add (hf : Rational f) (hg : Rational g) : Rational (fun t => f t + g t) := by
  obtain ⟨p, q, hq, he⟩ := hf
  obtain ⟨a, b, hb, he'⟩ := hg
  refine ⟨p*b+q*a, q*b, mul_ne_zero hq hb, ?_⟩
  filter_upwards [he, he', general_ne hq, general_ne hb] with t h h' hu hv
  rw [h, h', map_add, map_mul, map_mul, map_mul]
  field_simp

theorem neg (hf : Rational f) : Rational (fun t => -f t) := by
  obtain ⟨p, q, hq, he⟩ := hf
  exact ⟨-p, q, hq, he.mono fun _ h => by simp only [h, map_neg, neg_div]⟩

theorem sub (hf : Rational f) (hg : Rational g) : Rational (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Rational f) (hg : Rational g) : Rational (fun t => f t * g t) := by
  obtain ⟨p, q, hq, he⟩ := hf
  obtain ⟨a, b, hb, he'⟩ := hg
  refine ⟨p*a, q*b, mul_ne_zero hq hb, ?_⟩
  filter_upwards [he, he'] with t h h'
  rw [h, h', map_mul, map_mul, div_mul_div_comm]

theorem inv (hf : Rational f) : Rational (fun t => (f t)⁻¹) := by
  obtain ⟨p, q, _, he⟩ := hf
  by_cases hp : p = 0
  · exact zero.congr (he.mono fun _ h => by simp [h, hp])
  exact ⟨q, p, hp, he.mono fun _ h => by simp only [h, inv_div]⟩

theorem div (hf : Rational f) (hg : Rational g) : Rational (fun t => f t / g t) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem sum {I : Type} [Fintype I] {F : I → Vec d → ℂ}
    (h : ∀ i, Rational (F i)) : Rational (fun t => ∑ i, F i t) := by
  classical
  suffices ∀ s : Finset I, Rational (fun t => ∑ i ∈ s, F i t) from this _
  intro s
  induction s using Finset.induction with
  | empty => simpa using zero (d := d)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem analytic (hf : Rational f) : ∀ᶠ z in general d, AnalyticAt ℂ f z := by
  obtain ⟨p, q, hq, he⟩ := hf
  filter_upwards [general_ne hq, general_nhds he] with t ht he
  exact ((analytic_eval p t).div (analytic_eval q t) ht).congr (EventuallyEq.symm he)

theorem dichotomy (hf : Rational f) :
    (∀ᶠ t in general d, f t = 0) ∨ (∀ᶠ t in general d, f t ≠ 0) := by
  obtain ⟨p, q, hq, he⟩ := hf
  by_cases hp : p = 0
  · exact Or.inl (he.mono fun t h => by rw [h, hp, map_zero, zero_div])
  right
  filter_upwards [he, general_ne hp, general_ne hq] with t h h₁ h₂
  rw [h]
  exact div_ne_zero h₁ h₂

theorem eq_general (hf : Rational f) (hg : Rational g) (h : f =ᶠ[𝓝 z] g) : f =ᶠ[general d] g := by
  rcases (hf.sub hg).dichotomy with he | he
  · exact he.mono fun _ h => sub_eq_zero.mp h
  exact (general_freq he z (h.mono fun _ h => not_not.mpr (sub_eq_zero.mpr h))).elim

theorem ne_general (hf : Rational f) (h : ContinuousAt f z) (hn : f z ≠ 0) :
    ∀ᶠ t in general d, f t ≠ 0 := by
  rcases hf.dichotomy with he | he
  · exact (hn (general_at he h continuousAt_const)).elim
  exact he
end Rational

end
end ZilberPink.Coordinates.Descent

/-!
## A common denominator in affine coordinates
-/

namespace ZilberPink.Coordinates.Descent
open Filter
open scoped Topology
noncomputable section
variable {d : ℕ} {z : Vec d} {I : Type}

/-- A tuple of rational functions with a common denominator. -/
structure Fractions (d : ℕ) (I : Type) where
  num : I → Poly d
  den : Poly d
  nonzero : den ≠ 0

namespace Fractions
variable (A : Fractions d I)

def eval (t : Vec d) (i : I) : ℂ := ev t (A.num i) / ev t A.den

theorem rational (i : I) : Rational (fun t => A.eval t i) :=
  ⟨A.num i, A.den, A.nonzero, .of_forall fun _ => rfl⟩

theorem analyticAt (h : ev z A.den ≠ 0) (i : I) :
    AnalyticAt ℂ (fun t => A.eval t i) z :=
  (analytic_eval (A.num i) z).div (analytic_eval A.den z) h

theorem regular (h : ev z A.den ≠ 0) (i : I) :
    RegularOverAlgebraics (fun t => z+t) (fun t => A.eval (z+t) i) :=
  .of_ratio (continuous_const.add continuous_id).continuousAt (by simpa using h) (.of_forall fun _ => rfl)

variable [Fintype I]

private theorem common (p q : I → Poly d) (h : ∀ i, q i ≠ 0) :
    ∃ A : Fractions d I, A.den = ∏ i, q i ∧
      ∀ t, ev t A.den ≠ 0 → ∀ i, A.eval t i = ev t (p i) / ev t (q i) := by
  classical
  let u := fun i => ∏ j ∈ Finset.univ.erase i, q j
  let A : Fractions d I := ⟨fun i => p i * u i, ∏ i, q i,
    Finset.prod_ne_zero_iff.mpr (fun i _ => h i)⟩
  refine ⟨A, rfl, fun t ht i => ?_⟩
  have he : A.den = q i * u i := (Finset.mul_prod_erase _ q (Finset.mem_univ i)).symm
  rw [he, map_mul] at ht
  unfold eval
  rw [he, show A.num i = p i * u i from rfl, map_mul, map_mul]
  exact mul_div_mul_right _ _ (right_ne_zero_of_mul ht)

theorem of_rational {f : Vec d → I → ℂ} (hf : ∀ i, Rational (fun t => f t i)) :
    ∃ A : Fractions d I, f =ᶠ[general d] A.eval := by
  choose p q hq he using hf
  obtain ⟨A, _, h⟩ := common p q hq
  refine ⟨A, ?_⟩
  filter_upwards [eventually_all.mpr he, general_ne A.nonzero] with t ht hd
  exact funext fun i => (ht i).trans (h t hd i).symm

theorem of_germ {f : Vec d → I → ℂ}
    (hf : ∀ i, RegularOverAlgebraics (fun t => z+t) (fun t => f (z+t) i)) :
    ∃ A : Fractions d I, ev z A.den ≠ 0 ∧ f =ᶠ[𝓝 z] A.eval := by
  choose p q he using hf
  have hq (i) : ev z (q i) ≠ 0 := by
    have ht := (he i).self_of_nhds.1
    simpa only [add_zero] using ht
  obtain ⟨A, hd, h⟩ := common p q (fun i h => hq i (by rw [h, map_zero]))
  have hn : ev z A.den ≠ 0 := by
    rw [hd, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hq i
  refine ⟨A, hn, ?_⟩
  have hl : Tendsto (fun t : Vec d => t-z) (𝓝 z) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const : Continuous (fun t : Vec d => t-z)).tendsto z
  filter_upwards [hl.eventually (eventually_all.mpr he), (analytic_eval A.den z).continuousAt.eventually_ne hn]
    with t he ht
  simp only [add_sub_cancel] at he
  exact funext fun i => (he i).2.trans (h t ht i).symm
end Fractions

/-- Partial derivative in the direction of one coordinate vector. -/
def slope (f : Vec d → ℂ) (i : Fin d) (t : Vec d) := fderiv ℂ f t (Pi.single i 1)

theorem slope_eval (p : Poly d) (i : Fin d) (t : Vec d) :
    slope (fun t => ev t p) i t = ev t (MvPolynomial.pderiv i p) := by
  have h := fderiv_value p (t := t) (h := id) analyticAt_id (Pi.single i 1)
  have hi (j : Fin d) : fderiv ℂ (fun t : Vec d => t j) t (Pi.single i 1) =
      (Pi.single i 1 : Vec d) j := by
    rw [show (fun t : Vec d => t j) = (ContinuousLinearMap.proj j : Vec d →L[ℂ] ℂ) from rfl,
      ContinuousLinearMap.fderiv]
    rfl
  simpa only [id_eq, hi, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h

theorem slope_ratio {f : Vec d → ℂ} {p q : Poly d} (hn : ev z q ≠ 0)
    (h : f =ᶠ[𝓝 z] (fun t => ev t p / ev t q)) (i : Fin d) :
    slope f i z * ev z q ^ 2 = ev z (MvPolynomial.pderiv i p * q - p * MvPolynomial.pderiv i q) := by
  have ha := ((analytic_eval p z).div (analytic_eval q z) hn).congr h.symm
  have he : (fun t => f t * ev t q) =ᶠ[𝓝 z] (fun t => ev t p) := by
    filter_upwards [h, (analytic_eval q z).continuousAt.eventually_ne hn] with t ht hq
    exact (eq_div_iff hq).mp ht
  have hh : slope (fun t => f t * ev t q) i z = slope (fun t => ev t p) i z :=
    congrArg (fun L : Vec d →L[ℂ] ℂ => L (Pi.single i 1)) he.fderiv_eq
  have hmul : slope (fun t => f t * ev t q) i z =
      f z * slope (fun t => ev t q) i z + ev z q * slope f i z := by
    unfold slope
    rw [fderiv_fun_mul ha.differentiableAt (analytic_eval q z).differentiableAt]
    rfl
  rw [hmul, slope_eval, slope_eval] at hh
  rw [map_sub, map_mul, map_mul]
  linear_combination ev z q * hh - ev z (MvPolynomial.pderiv i q) * he.self_of_nhds

theorem Rational.slope {f : Vec d → ℂ} (hf : Rational f) (i : Fin d) :
    Rational (slope f i) := by
  obtain ⟨p, q, hq, he⟩ := hf
  refine ⟨MvPolynomial.pderiv i p * q - p * MvPolynomial.pderiv i q, q^2, pow_ne_zero _ hq, ?_⟩
  filter_upwards [general_nhds he, general_ne hq] with t ht hn
  rw [map_pow, eq_div_iff (pow_ne_zero _ hn)]
  exact slope_ratio hn ht i

end
end ZilberPink.Coordinates.Descent

/-!
## Rational changes of filtered frames

The comparison of two flags is the vanishing of specified entries of
the change of basis. These equations pass from one analytic germ to
general points, then to every point where the frames are continuous
and nonsingular.
-/

namespace ZilberPink.Coordinates.Descent

open Filter Matrix FlagJets.Recenter Fuchsian.FilteredLine
open scoped Topology
noncomputable section

variable {d r : ℕ} {z : Vec d} {A B : Vec d → Mat r} {a : Fin r → ℤ}

/-- Entrywise rationality over the algebraic numbers on a dense open. -/
def RationalMat (A : Vec d → Mat r) : Prop := ∀ i j, Rational (fun t => A t i j)

namespace RationalMat

theorem congr (h : RationalMat A) (he : A =ᶠ[general d] B) : RationalMat B :=
  fun i j => (h i j).congr (he.mono fun _ ht => congrArg (fun M : Mat r => M i j) ht)

theorem zero : RationalMat (fun _ : Vec d => (0 : Mat r)) := fun _ _ => Rational.zero

theorem one : RationalMat (fun _ : Vec d => (1 : Mat r)) := by
  intro i j
  simp only [Matrix.one_apply]
  split <;> first | exact Rational.zero | exact Rational.one

theorem sum {I : Type} [Fintype I] {F : I → Vec d → Mat r}
    (h : ∀ i, RationalMat (F i)) : RationalMat (fun t => ∑ i, F i t) := by
  intro i j
  simp only [Matrix.sum_apply]
  exact Rational.sum fun k => h k i j

theorem sub (h : RationalMat A) (k : RationalMat B) : RationalMat (fun t => A t - B t) :=
  fun i j => (h i j).sub (k i j)

theorem smul {f : Vec d → ℂ} (h : RationalMat A) (k : Rational f) :
    RationalMat (fun t => f t • A t) := fun i j => k.mul (h i j)

theorem mul (h : RationalMat A) (k : RationalMat B) : RationalMat (fun t => A t * B t) :=
  fun i j => Rational.sum fun u => (h i u).mul (k u j)

private theorem prod {I : Type} [Fintype I] {F : I → Vec d → ℂ}
    (h : ∀ i, Rational (F i)) : Rational (fun t => ∏ i, F i t) := by
  classical
  suffices ∀ s : Finset I, Rational (fun t => ∏ i ∈ s, F i t) from this _
  intro s
  induction s using Finset.induction with
  | empty => simpa using Rational.one (d := d)
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

theorem det (h : RationalMat A) : Rational (fun t => (A t).det) := by
  simp_rw [Matrix.det_apply']
  apply Rational.sum
  intro σ
  have he := prod fun i => h (σ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [hs] using he
  simpa [hs] using he.neg

theorem inv (h : RationalMat A) : RationalMat (fun t => (A t)⁻¹) := by
  intro i j
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine h.det.inv.mul (det ?_)
  intro u v
  simp_rw [Matrix.updateRow_apply]
  split
  · simp only [Pi.single_apply]
    split <;> first | exact Rational.zero | exact Rational.one
  exact h u v

theorem eq_general (h : RationalMat A) (k : RationalMat B) (he : A =ᶠ[𝓝 z] B) :
    A =ᶠ[general d] B := by
  have hu (i j) := (h i j).eq_general (k i j) (he.mono fun _ ht => congrArg (fun M : Mat r => M i j) ht)
  exact (eventually_all.mpr fun i => eventually_all.mpr (hu i)).mono fun _ ht => Matrix.ext ht

theorem analytic (h : RationalMat A) :
    ∀ᶠ z in general d, ∀ i j, AnalyticAt ℂ (fun t => A t i j) z :=
  eventually_all.mpr fun i => eventually_all.mpr fun j => (h i j).analytic

end RationalMat

private theorem steps_iff {U V : Mat r} (hu : U.det ≠ 0) (hv : V.det ≠ 0) :
    (∀ q, step a U q = step a V q) ↔ upper a (U⁻¹ * V) := by
  rw [← step_eq_iff (mul_det (inv_det hu) hv)]
  constructor
  · intro h q
    rw [step_mul, ← h q, ← step_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu)]
  intro h q
  have he := congrArg (fun S => U.mulVec '' S) (h q).symm
  simpa only [← step_mul, mul_one, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hu)] using he

/-- Apply with the second frame transported by any rational change of basis. -/
theorem RationalMat.steps_general (h : RationalMat A) (k : RationalMat B)
    (ha : ∀ᶠ t in general d, (A t).det ≠ 0) (hb : ∀ᶠ t in general d, (B t).det ≠ 0)
    (he : ∀ᶠ t in 𝓝 z, ∀ q, step a (A t) q = step a (B t) q) :
    ∀ᶠ t in general d, ∀ q, step a (A t) q = step a (B t) q := by
  obtain ⟨w, hw, he⟩ := ((general_freq (general_nhds (ha.and hb)) z).and_eventually he.eventually_nhds).exists
  have ht (i j) : ∀ᶠ t in general d, a i < a j → ((A t)⁻¹ * B t) i j = 0 := by
    by_cases hij : a i < a j
    · have hl : ∀ᶠ t in 𝓝 w, ((A t)⁻¹ * B t) i j = 0 := by
        filter_upwards [hw, he] with t ht he
        exact (steps_iff ht.1 ht.2).mp he i j hij
      exact (((h.inv.mul k) i j).eq_general Rational.zero hl).mono fun _ ht _ => ht
    exact .of_forall fun _ hh => (hij hh).elim
  filter_upwards [ha, hb, eventually_all.mpr fun i => eventually_all.mpr (ht i)] with t h₁ h₂ ht
  exact (steps_iff h₁ h₂).mpr ht

/-- Continuity and nonsingularity at the point suffice for specialization. -/
theorem steps_at (he : ∀ᶠ t in general d, ∀ q, step a (A t) q = step a (B t) q)
    (ha : ContinuousAt A z) (hb : ContinuousAt B z) (hu : (A z).det ≠ 0) (hv : (B z).det ≠ 0) :
    ∀ q, step a (A z) q = step a (B z) q := by
  have hi : ContinuousAt Inv.inv (A z) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hu
  have hg : ContinuousAt (fun t => (A t)⁻¹ * B t) z := (hi.comp ha).mul hb
  have hd : Continuous (fun M : Mat r => M.det) := continuous_id.matrix_det
  refine (steps_iff hu hv).mpr fun i j hij => ?_
  by_contra! hn
  have hk := (continuousAt_pi.mp (continuousAt_pi.mp hg i) j).eventually_ne hn
  obtain ⟨t, ht, h₁, h₂, h₃⟩ := ((general_freq he z).and_eventually
    (((hd.continuousAt.comp ha).eventually_ne hu).and (((hd.continuousAt.comp hb).eventually_ne hv).and hk))).exists
  exact h₃ ((steps_iff h₁ h₂).mp ht i j hij)

end
end ZilberPink.Coordinates.Descent
