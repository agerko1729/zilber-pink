import ZilberPink.HeckeNullCross
import ZilberPink.HeckeDriveSheet

/-!
# Complexifying the constraints from a dense family of sheets

The rational transformations of the output can differ
for each sheet. Their common four-point identity
extends to complex transformations of the input.
-/

namespace ZilberPink.Legendre.HeckeNull

open Set Function Filter Coordinates Precision.RealScale HeckeDrive
open scoped Topology
noncomputable section

def param (P : Param) : Quad := ![(P.1 + P.2.1 * P.2.2:ℝ),P.2.1,P.2.2,1]

theorem det_param (P : Param) : det (param P) = P.1 := by simp [det,param]

theorem denom_param (P : Param) (z : ℂ) : denom (param P) z = 1 + (P.2.2:ℂ)*z := add_comm ..

theorem eval_param (P : Param) {z : ℂ} (hz : 0 < z.im) : eval (param P) z = run P z := by
  unfold eval
  rw [denom_param]
  have h := HeckeDrive.den_ne P hz
  change (((P.1+P.2.1*P.2.2:ℝ):ℂ)*z+(P.2.1:ℂ)) / _ = (P.2.1:ℂ) + _
  rw [div_eq_iff h,add_mul,div_mul_cancel₀ _ h]
  push_cast
  ring

def rational (M : Quad) : Prop := ∀ i, ∃ q : ℚ, (q:ℂ) = M i

def Drives (U : Set ℂ) (f g : ℂ × ℂ → ℂ) (P : Param) : Prop :=
  Rational P ∧ 0 < P.1 ∧ ∃ M : Quad, rational M ∧ det M ≠ 0 ∧
    ∀ z ∈ U, Relates M (f (z,run P z)) (g (z,run P z))

def Condition (U V : Set ℂ) (f g : ℂ × ℂ → ℂ) : Prop :=
  ∀ (x y M : Quad), (∀ i, x i ∈ U) → (∀ i, y i ∈ V) → det M ≠ 0 → (∀ i, Relates M (x i) (y i)) →
    cross (fun i => f (x i,y i)) (fun i => g (x i,y i)) = 0

variable {U V : Set ℂ} {f g : ℂ × ℂ → ℂ}

theorem Condition.swap (h : Condition U V f g) : Condition V U (f ∘ Prod.swap) (g ∘ Prod.swap) :=
  fun y x M hy hx hd he => h x y (reverse M) hx hy ((det_reverse M).symm ▸ hd) (fun i => (he i).reverse)

theorem Condition.flip (h : Condition U V f g) : Condition U V g f := by
  intro x y M hx hy hd he
  rw [cross_swap,h x y M hx hy hd he,neg_zero]

private def reparam (M : Quad) : Param :=
  ((det M / M 3^2).re,(M 1 / M 3).re,(M 2 / M 3).re)

private theorem recover (P : Param) : reparam (param P) = P := by
  rw [reparam,det_param]
  simp [param]

private theorem real_eval {M : Quad} (h : M ∈ realSlice 4) (h₃ : M 3 ≠ 0) {z : ℂ} (hz : denom M z ≠ 0) :
    eval M z = run (reparam M) z := by
  have hr (i) : (↑(M i).re : ℂ) = M i := Complex.ext rfl (h i).symm
  have he : ((reparam M).1:ℂ) = det M / M 3^2 := by
    unfold reparam det
    rw [←hr 0,←hr 1,←hr 2,←hr 3]
    simp only [←Complex.ofReal_mul,←Complex.ofReal_sub,←Complex.ofReal_pow,←Complex.ofReal_div,Complex.ofReal_re]
  have ht (i) : (((M i / M 3).re:ℝ):ℂ) = M i / M 3 := by
    rw [←hr i,←hr 3,←Complex.ofReal_div,Complex.ofReal_re]
  have hh : 1 + M 2 / M 3 * z = denom M z / M 3 := by unfold denom;field_simp;ring
  unfold run
  rw [he]
  dsimp only [reparam]
  rw [ht,ht,hh]
  unfold eval
  field_simp
  unfold denom det
  ring

theorem continue_values {x : Quad} (hx : ∀ i, 0 < (x i).im) {D : Quad → ℂ} {H : Set Param}
    (hv : IsOpen V) (hc : Convex ℝ V) (ha : AnalyticOnNhd ℂ D (locus V x))
    (hD : ∀ A B, (∀ i, eval A (x i) = eval B (x i)) → D A = D B)
    (hh : ∀ p ∈ H, D (param p) = 0) {P : Param} (hp : P ∈ interior (closure H))
    (h₀ : ∀ i, run P (x i) ∈ V) {M : Quad} (hj : M ∈ locus V x) : D M = 0 := by
  have hk (p : Param) (hp' : p ∈ closure H) (hk' : param p ∈ locus V x) : D (param p) = 0 := by
    have ht : Continuous param := by unfold param;fun_prop
    have he := (ha _ hk').continuousAt.comp ht.continuousAt
    exact isClosed_singleton.mem_of_frequently_of_tendsto ((mem_closure_iff_frequently.mp hp').mono hh) he
  have hi : param P ∈ locus V x := by
    intro i
    rw [denom_param,eval_param _ (hx i)]
    exact ⟨HeckeDrive.den_ne _ (hx i),h₀ i⟩
  have ht : param P ∈ realSlice 4 := by intro i;fin_cases i <;> simp [param]
  have hr : ContinuousAt reparam (param P) := by
    have hh : param P 3 ≠ 0 := one_ne_zero
    have hh' := pow_ne_zero 2 hh
    unfold reparam det
    fun_prop
  have hp' := hr.eventually (show closure H ∈ 𝓝 (reparam (param P)) from
    (recover P).symm ▸ mem_interior_iff_mem_nhds.mp hp)
  have h₃ := (continuous_apply (3:Fin 4)).continuousAt.eventually_ne (show param P 3 ≠ 0 from one_ne_zero)
  have hl : ∀ᶠ A in 𝓝 (param P), D A = 0 := by
    apply realSlice_identity ht (ha _ hi)
    filter_upwards [hp',h₃,(isOpen_locus hv x).mem_nhds hi] with A hA hne hh hs
    have hj (i) : eval A (x i) = eval (param (reparam A)) (x i) := by
      rw [eval_param _ (hx i),real_eval hs hne (hh i).1]
    have hv' : param (reparam A) ∈ locus V x := by
      intro i
      rw [denom_param,←hj]
      exact ⟨HeckeDrive.den_ne _ (hx i),(hh i).2⟩
    rw [hD _ _ hj]
    exact hk _ hA hv'
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (preconnected_locus hc ⟨_,h₀ 0⟩ x) hi hl hj

theorem extends_condition (hf : AnalyticOnNhd ℂ f (U ×ˢ V)) (hg : AnalyticOnNhd ℂ g (U ×ˢ V))
    (hv : IsOpen V) (hc : Convex ℝ V) (hu : ∀ z ∈ U, 0 < z.im) {P : Param}
    (hp : P ∈ interior (closure {p | Drives U f g p})) (h₀ : MapsTo (run P) U V) : Condition U V f g := by
  intro x y M hx hy hd he
  let D := fun A : Quad => cross (fun i => f (x i,eval A (x i))) (fun i => g (x i,eval A (x i)))
  have ha : AnalyticOnNhd ℂ D (locus V x) := by
    intro A hA
    have hk (i) : AnalyticAt ℂ (fun B => (x i,eval B (x i))) A := analyticAt_const.prod (eval_analytic _ (hA i).1)
    exact cross_analytic (fun i => (hf _ ⟨hx i,(hA i).2⟩).comp (hk i)) (fun i => (hg _ ⟨hx i,(hA i).2⟩).comp (hk i))
  have hr : ∀ p, Drives U f g p → D (param p) = 0 := by
    rintro q ⟨_,_,A,_,hd',he'⟩
    have ht (i) : Relates A (f (x i,eval (param q) (x i))) (g (x i,eval (param q) (x i))) := by
      rw [eval_param _ (hu _ (hx i))]
      exact he' _ (hx i)
    exact relates_cross hd' ht
  have hj : M ∈ locus V x := fun i => ⟨(he i).denom_ne hd,((he i).eq_eval hd) ▸ hy i⟩
  have hf' := continue_values (fun i => hu _ (hx i)) hv hc ha
    (fun A B h => by simp only [D,h]) hr hp (fun i => h₀ (hx i)) hj
  change D M = 0 at hf'
  simpa only [D,← (he _).eq_eval hd] using hf'

end
end ZilberPink.Legendre.HeckeNull
