import ZilberPink.Recenter.Pade
import ZilberPink.Recenter.Projective
import ZilberPink.Recenter.Regular

/-!
# Arithmeticity of the projective connection
-/

/-!
## The connection of a projective frame

Subtract the logarithmic derivative of the determinant divided by
the rank. The remaining form is unchanged by a constant change of
flat basis and by multiplication of the frame by a scalar germ.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Filter Matrix
open scoped Topology
noncomputable section

variable {d r : ℕ} {A B : Vec d → Mat r}

/-- The connection matrix in a locally determinant-normalized frame. -/
def form (A : Vec d → Mat r) (x v : Vec d) : Mat r :=
  (A x)⁻¹ * derivativeAt A x v - (fderiv ℂ (fun y => (A y).det) x v / (r * (A x).det)) • 1

theorem form_shift (A : Vec d → Mat r) (x v : Vec d) :
    form (fun y => A (x+y)) 0 v = form A x v := by
  simp only [form, derivativeAt_shift, fderiv_comp_add_left (f := fun t => (A t).det), add_zero]

theorem form_congr {x : Vec d} (h : A =ᶠ[𝓝 x] B) (v : Vec d) :
    form A x v = form B x v := by
  have he : (fun y => (A y).det) =ᶠ[𝓝 x] fun y => (B y).det :=
    h.mono fun _ hy => congrArg Matrix.det hy
  rw [form, form, derivativeAt_congr h, he.fderiv_eq, h.self_of_nhds]

theorem form_analytic {v : Vec d} (h : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0)
    (hn : (A 0).det ≠ 0) (i j : Fin r) : AnalyticAt ℂ (fun t => form A t v i j) 0 := by
  have nr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := i.isLt; omega)
  have hd := analytic_det_frame h
  have hv (a b : Fin r) : AnalyticAt ℂ (fun t => derivativeAt A t v a b) 0 :=
    ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (h a b).fderiv
  have hf : AnalyticAt ℂ (fun t => fderiv ℂ (fun y => (A y).det) t v) 0 :=
    ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hd.fderiv
  exact (analytic_mul_frame (analytic_inverse_frame h hn) hv i j).sub
    ((hf.div (analyticAt_const.mul hd) (mul_ne_zero nr hn)).mul analyticAt_const)

variable (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hn : (A 0).det ≠ 0)

include ha in
theorem form_mul_left {T : Mat r} (hT : T.det ≠ 0) (v : Vec d) :
    form (fun y => T * A y) 0 v = form A 0 v := by
  have hz : derivativeAt (fun _ : Vec d => T) 0 v = 0 := by ext; simp [derivativeAt]
  unfold form
  rw [derivativeAt_mul (c := fun _ => T) (fun _ _ => differentiableAt_const _)
    (fun i j => (ha i j).differentiableAt), hz, zero_mul, add_zero]
  simp only [det_mul, Matrix.mul_inv_rev, mul_assoc,
    nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hT)]
  have hd := analytic_det_frame ha
  rw [fderiv_const_mul hd.differentiableAt]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, mul_left_comm (r : ℂ) T.det, mul_div_mul_left _ _ hT]

theorem derivative_smul {a : Vec d → ℂ} {x : Vec d} (ha : DifferentiableAt ℂ a x)
    (hA : ∀ i j, DifferentiableAt ℂ (fun t => A t i j) x) (v : Vec d) :
    derivativeAt (fun y => a y • A y) x v =
      a x • derivativeAt A x v + fderiv ℂ a x v • A x := by
  ext i j
  change fderiv ℂ (fun t => a t * A t i j) x v = _
  rw [fderiv_fun_mul ha (hA i j)]
  simp [derivativeAt, mul_comm]

include ha hn in
theorem form_scale (hr : 0 < r) {a : Vec d → ℂ} (hh : AnalyticAt ℂ a 0) (h₀ : a 0 ≠ 0) (v : Vec d) :
    form (fun y => a y • A y) 0 v = form A 0 v := by
  have hd := analytic_det_frame ha
  have he : (a 0 • A 0).det ≠ 0 := by
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ h₀) hn
  have hf : (a 0 • A 0)⁻¹ * derivativeAt (fun y => a y • A y) 0 v =
      (A 0)⁻¹ * derivativeAt A 0 v + (fderiv ℂ a 0 v / a 0) • 1 := by
    have h : (a 0 • A 0) * ((A 0)⁻¹ * derivativeAt A 0 v + (fderiv ℂ a 0 v / a 0) • 1) =
        derivativeAt (fun y => a y • A y) 0 v := by
      rw [derivative_smul hh.differentiableAt (fun i j => (ha i j).differentiableAt),
        mul_add, smul_mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hn),
        mul_smul_comm, mul_one, smul_smul, div_mul_cancel₀ _ h₀]
    rw [← h, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr he)]
  have hg : fderiv ℂ (fun y => (a y • A y).det) 0 v / (r * (a 0 • A 0).det) =
      fderiv ℂ (fun y => (A y).det) 0 v / (r * (A 0).det) + fderiv ℂ a 0 v / a 0 := by
    have hn' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
    simp only [det_smul, Fintype.card_fin]
    rw [fderiv_fun_mul (show AnalyticAt ℂ (fun t => a t ^ r) 0 from hh.pow r).differentiableAt hd.differentiableAt]
    rw [show (fun y => a y ^ r) = a ^ r from rfl, fderiv_pow _ hh.differentiableAt]
    have hp : a 0 ^ (r - 1) * a 0 = a 0 ^ r := by rw [← pow_succ, Nat.sub_add_cancel hr]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul]
    field_simp
    rw [← hp]
    ring
  unfold form
  rw [hf, hg, add_smul]
  abel

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## The connection in a Padé frame

A constant projective coordinate change transforms the frame by left
multiplication and a scalar germ. The trace-free connection form
is therefore independent of that change.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter.Pade

open Filter Matrix
open scoped Topology
noncomputable section

variable {d k : ℕ} {f g : Vec d → ℂ} {v : Vec d} {T : Mat 2}

def field (k : ℕ) (v : Vec d) (f : Vec d → ℂ) (y : Vec d) : Mat 2 :=
  frame k (fun i => coeff v f i y)

theorem K_analytic (k : ℕ) (v : Vec d) (hf : AnalyticAt ℂ f 0) (i j : Fin k) :
    AnalyticAt ℂ (fun y => K k (fun n => coeff v f n y) i j) 0 :=
  coeff_analytic v hf (k+i.val-j.val)

theorem field_analytic (hf : AnalyticAt ℂ f 0) (hn : (K k (fun i => coeff v f i 0)).det ≠ 0)
    (i j : Fin 2) : AnalyticAt ℂ (fun y => field k v f y i j) 0 := by
  let c := fun y n => coeff v f n y
  have hs (a : Fin k) : AnalyticAt ℂ (fun y => solution k (c y) a) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (analytic_inverse_frame (K_analytic k v hf) hn a b).mul (coeff_analytic v hf (k+b.val+1)).neg
  have hq (n : ℕ) : AnalyticAt ℂ (fun y => q k (c y) n) 0 := by
    cases n with
    | zero => exact analyticAt_const
    | succ n =>
      simp only [q, extend]
      split <;> first | exact hs _ | exact analyticAt_const
  have hp : AnalyticAt ℂ (fun y => p k (c y) k) 0 := by
    simp only [p, if_pos le_rfl, conv]
    exact Finset.analyticAt_fun_sum _ fun a _ => (hq a).mul (coeff_analytic v hf (k-a))
  fin_cases i <;> fin_cases j
  · exact hp
  · exact coeff_analytic v hf 0
  · exact hq k
  · exact analyticAt_const

private theorem mobius_coeff {y : Vec d} (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y)
    (h : ∀ᶠ z in 𝓝 y, T 0 0 * f z + T 0 1 = g z * (T 1 0 * f z + T 1 1)) :
    Mobius k (fun i => coeff v f i y) (fun i => coeff v g i y) T := by
  let F := fun t : ℂ => f (y + t • v)
  let G := fun t : ℂ => g (y + t • v)
  have hL : AnalyticAt ℂ (fun t : ℂ => y + t • v) 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hF : AnalyticAt ℂ F 0 := hf.comp_of_eq hL (by simp)
  have hG : AnalyticAt ℂ G 0 := hg.comp_of_eq hL (by simp)
  have ht : Tendsto (fun t : ℂ => y + t • v) (𝓝 0) (𝓝 y) := by simpa using hL.continuousAt.tendsto
  have hm : (fun t => T 0 0 * F t + T 0 1) =ᶠ[𝓝 0]
      fun t => T 1 0 * (F t * G t) + T 1 1 * G t := by
    filter_upwards [ht.eventually h] with t hu
    rw [show T 0 0 * F t + T 0 1 = G t * (T 1 0 * F t + T 1 1) from hu]
    ring
  intro n _
  have he := FrameTaylor.scaled_congr 1 hm n
  rw [FrameTaylor.scaled_add _ (analyticAt_const.fun_mul hF) analyticAt_const,
    FrameTaylor.scaled_add _ (analyticAt_const.fun_mul (hF.fun_mul hG)) (analyticAt_const.fun_mul hG),
    FrameTaylor.scaled_const, FrameTaylor.scaled_const_mul, FrameTaylor.scaled_const_mul,
    FrameTaylor.scaled_const_mul, FrameTaylor.scaled_mul _ hF hG] at he
  simpa only [FrameTaylor.scaled, one_pow, one_mul, OrbitDescent.Jet.coeff, F, G, coeff, conv] using he

theorem covariance (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hT : T.det ≠ 0)
    (h : ∀ᶠ z in 𝓝 0, T 0 0 * f z + T 0 1 = g z * (T 1 0 * f z + T 1 1))
    (hn : (K k (fun i => coeff v f i 0)).det ≠ 0) (hd : (field k v f 0).det ≠ 0) :
    (K k (fun i => coeff v g i 0)).det ≠ 0 ∧ (field k v g 0).det ≠ 0 ∧
      ∀ u, form (field k v g) 0 u = form (field k v f) 0 u := by
  have hm := mobius_coeff (k := k) (v := v) hf hg h
  refine ⟨hm.ordinary hn hT, hm.nonsingular hn hT hd, fun u => ?_⟩
  let L := fun y => T 1 0 * coeff v f 0 y + T 1 1
  have hz : L 0 ≠ 0 := hm.denominator_ne_zero hT
  have ha : AnalyticAt ℂ L 0 := (analyticAt_const.mul (coeff_analytic v hf 0)).add analyticAt_const
  have he : field k v g =ᶠ[𝓝 0] fun y => (L y)⁻¹ • (T * field k v f y) := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt, eventually_eventually_nhds.mpr h,
      (analytic_det_frame (K_analytic k v hf)).continuousAt.eventually_ne hn] with y hy hy' hh hk
    have hs := mobius_coeff (k := k) (v := v) hy hy' hh
    exact hs.frame_eq hk (hs.ordinary hk hT) (hs.denominator_ne_zero hT)
  have he' : (T * field k v f 0).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hT hd
  have hF := field_analytic hf hn
  have hA := analytic_mul_frame (A := fun _ => T) (fun _ _ => analyticAt_const) hF
  exact (form_congr he u).trans ((form_scale hA he' (by decide) (ha.inv hz) (inv_ne_zero hz) u).trans
    (form_mul_left hF hT u))

end
end ZilberPink.Coordinates.FlagJets.Recenter.Pade

/-!
## Conjugation of the connection in a Padé frame

Work with the values and directional derivatives of analytic
entries. Field maps act only on these numbers.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open Filter Matrix
noncomputable section
variable {d r : ℕ} {σ : ℂ ≃+* ℂ} {u : Vec d} {f g a b : Vec d → ℂ}

private structure First (σ : ℂ ≃+* ℂ) (u : Vec d) (f g : Vec d → ℂ) : Prop where
  left : AnalyticAt ℂ f 0
  right : AnalyticAt ℂ g 0
  value : σ (f 0) = g 0
  slope : σ (fderiv ℂ f 0 u) = fderiv ℂ g 0 (σ ∘ u)

namespace First

private theorem const {x : ℂ} (h : σ x = x) :
    First σ u (fun _ => x) (fun _ => x) :=
  ⟨analyticAt_const, analyticAt_const, h, by simp⟩

private theorem add (h : First σ u f g) (j : First σ u a b) :
    First σ u (fun y => f y + a y) (fun y => g y + b y) := by
  refine ⟨h.left.add j.left, h.right.add j.right, by rw [map_add, h.value, j.value], ?_⟩
  rw [fderiv_fun_add h.left.differentiableAt j.left.differentiableAt,
    fderiv_fun_add h.right.differentiableAt j.right.differentiableAt]
  simp only [ContinuousLinearMap.add_apply, map_add, h.slope, j.slope]

private theorem mul (h : First σ u f g) (j : First σ u a b) :
    First σ u (fun y => f y * a y) (fun y => g y * b y) := by
  refine ⟨h.left.mul j.left, h.right.mul j.right, by rw [map_mul, h.value, j.value], ?_⟩
  rw [fderiv_fun_mul h.left.differentiableAt j.left.differentiableAt,
    fderiv_fun_mul h.right.differentiableAt j.right.differentiableAt]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, map_add, map_mul,
    h.slope, j.slope, h.value, j.value]

private theorem neg (h : First σ u f g) :
    First σ u (fun y => -f y) (fun y => -g y) := by
  simpa only [neg_one_mul] using (const (x := -1) (by simp)).mul h

private theorem inv (h : First σ u f g) (hf : f 0 ≠ 0) :
    First σ u (fun y => (f y)⁻¹) (fun y => (g y)⁻¹) := by
  have hg : g 0 ≠ 0 := by rwa [← h.value, map_ne_zero]
  refine ⟨h.left.inv hf, h.right.inv hg, by rw [map_inv₀, h.value], ?_⟩
  have h₁ := (hasDerivAt_inv hf).comp_hasFDerivAt 0 h.left.differentiableAt.hasFDerivAt
  have h₂ := (hasDerivAt_inv hg).comp_hasFDerivAt 0 h.right.differentiableAt.hasFDerivAt
  simp only [Function.comp_def] at h₁ h₂
  rw [h₁.fderiv, h₂.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, map_mul, map_neg, map_inv₀, map_pow, h.value, h.slope]

variable {I : Type} {F G : I → Vec d → ℂ}

private theorem sum (S : Finset I) (h : ∀ i, First σ u (F i) (G i)) :
    First σ u (fun y => ∑ i ∈ S, F i y) (fun y => ∑ i ∈ S, G i y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const (u := u) (map_zero σ)
  | insert i S hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

private theorem prod (S : Finset I) (h : ∀ i, First σ u (F i) (G i)) :
    First σ u (fun y => ∏ i ∈ S, F i y) (fun y => ∏ i ∈ S, G i y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const (u := u) (map_one σ)
  | insert i S hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

variable {A B : Vec d → Mat r}
    (h : ∀ i j, First σ u (fun x => A x i j) (fun x => B x i j))

include h

private theorem det : First σ u (fun x => (A x).det) (fun x => (B x).det) := by
  simp_rw [Matrix.det_apply']
  refine sum _ fun π => (const ?_).mul (prod _ fun i => h (π i) i)
  exact map_intCast σ _

private theorem inverse (hn : (A 0).det ≠ 0) (i j : Fin r) :
    First σ u (fun x => (A x)⁻¹ i j) (fun x => (B x)⁻¹ i j) := by
  have hadj : First σ u (fun x => (A x).adjugate i j) (fun x => (B x).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply]
    apply det
    intro m n
    simp_rw [Matrix.updateRow_apply]
    by_cases he : m = j
    · simp only [if_pos he]; apply const
      by_cases hni : n = i <;> simp [Pi.single_apply, hni]
    · simp only [if_neg he]; exact h m n
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((det h).inv hn).mul hadj

private theorem map_form (hn : (A 0).det ≠ 0) (i j : Fin r) :
    σ (form A 0 u i j) = form B 0 (σ ∘ u) i j := by
  have he (m n : Fin r) : σ (derivativeAt A 0 u m n) = derivativeAt B 0 (σ ∘ u) m n :=
    (h m n).slope
  have hh (m n : Fin r) : σ ((A 0)⁻¹ m n) = (B 0)⁻¹ m n := (inverse h hn m n).value
  have hi : σ ((1 : Mat r) i j) = (1 : Mat r) i j := by
    by_cases ht : i = j <;> simp [Matrix.one_apply, ht]
  simp only [form, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    map_sub, map_sum, map_mul, map_div₀, map_natCast, he, hh, hi, (det h).value, (det h).slope]

end First

namespace Pade

variable {v : Vec d} {k : ℕ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : ∀ (v : Vec d) (n : ℕ), σ (iteratedDeriv n (fun t : ℂ => f (t • v)) 0) =
      iteratedDeriv n (fun t : ℂ => g (t • (σ ∘ v))) 0)

include hf hg h

private theorem coeff_first (u v : Vec d) (n : ℕ) :
    First σ u (coeff v f n) (coeff (σ ∘ v) g n) := by
  refine ⟨coeff_analytic v hf n, coeff_analytic _ hg n, ?_, coeff_fderiv_map v hf hg h n u⟩
  simp only [coeff, zero_add, map_div₀, map_natCast, h]

private theorem field_first (hn : (K k (fun i => coeff v f i 0)).det ≠ 0) (u : Vec d) (i j : Fin 2) :
    First σ u (fun y => field k v f y i j) (fun y => field k (σ ∘ v) g y i j) := by
  let c := fun y n => coeff v f n y
  let e := fun y n => coeff (σ ∘ v) g n y
  have hc := coeff_first hf hg h u v
  have hK (a b : Fin k) : First σ u (fun y => K k (c y) a b) (fun y => K k (e y) a b) :=
    hc (k + a.val - b.val)
  have hs (a : Fin k) : First σ u (fun y => solution k (c y) a) (fun y => solution k (e y) a) :=
    First.sum Finset.univ fun b => (First.inverse hK hn a b).mul (hc (k + b.val + 1)).neg
  have hq (n : ℕ) : First σ u (fun y => q k (c y) n) (fun y => q k (e y) n) := by
    cases n with
    | zero => exact First.const (map_one σ)
    | succ n =>
      simp only [q, extend]
      split
      · exact hs _
      · exact First.const (map_zero σ)
  have hp : First σ u (fun y => p k (c y) k) (fun y => p k (e y) k) := by
    simp only [p, if_pos le_rfl, conv]
    exact First.sum _ fun a => (hq a).mul (hc (k - a))
  fin_cases i <;> fin_cases j
  · exact hp
  · exact hc 0
  · exact hq k
  · exact First.const (map_one σ)

theorem map_ordinary (hn : (K k (fun n => coeff v f n 0)).det ≠ 0) (hd : (field k v f 0).det ≠ 0) :
    (K k (fun n => coeff (σ ∘ v) g n 0)).det ≠ 0 ∧ (field k (σ ∘ v) g 0).det ≠ 0 := by
  have hK (i j : Fin k) : First σ 0 (fun y => K k (fun n => coeff v f n y) i j)
      (fun y => K k (fun n => coeff (σ ∘ v) g n y) i j) := coeff_first hf hg h 0 v _
  have he := (First.det hK).value
  have hh := (First.det (field_first hf hg h hn 0)).value
  rw [← he, ← hh]
  exact ⟨(map_ne_zero σ).mpr hn, (map_ne_zero σ).mpr hd⟩

/-- Conjugacy of Taylor data implies numerical conjugacy of the
trace-free Padé connection at the center. -/
theorem map_form (hn : (K k (fun n => coeff v f n 0)).det ≠ 0) (hd : (field k v f 0).det ≠ 0)
    (u : Vec d) (i j : Fin 2) :
    σ (form (field k v f) 0 u i j) = form (field k (σ ∘ v) g) 0 (σ ∘ u) i j :=
  First.map_form (field_first hf hg h hn u) hd i j

end Pade

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## An arithmetic connection for a projective germ

Choose the first nonzero positive Taylor coefficient in one integral
direction. The Padé frame is nonsingular even at a critical point.
Its projective connection is independent of the projective coordinate.
Comparison at each nearby center therefore fixes the connection
coefficients under the automorphisms fixing that center.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Filter Matrix
open scoped Topology
noncomputable section

variable {d k : ℕ} {f : Vec d → ℂ} {x v : Vec d}

namespace Pade

private theorem coeff_shift (f : Vec d → ℂ) (v y t : Vec d) (i : ℕ) :
    coeff v (fun s => f (y+s)) i t = coeff v f i (y+t) := by simp only [coeff, add_assoc]

private theorem field_shift (k : ℕ) (v : Vec d) (f : Vec d → ℂ) (y : Vec d) :
    field k v (fun s => f (y+s)) = fun t => field k v f (y+t) := by
  funext t
  simp only [field, coeff_shift]

/-- These coefficients depend on the absolute coordinates. -/
theorem regular_form (hf : AnalyticAt ℂ f 0) (hc : Projective x f)
    (hv : ∀ i, IsAlgebraic ℚ (v i)) (hn : (K k (fun n => coeff v f n 0)).det ≠ 0)
    (hd : (field k v f 0).det ≠ 0) (l : Fin d) (i j : Fin 2) :
    RegularOverAlgebraics (fun t => x+t) (fun t => form (field k v f) t (Pi.single l 1) i j) := by
  let u : Vec d := Pi.single l 1
  apply regular_offset (form_analytic (field_analytic hf hn) hd i j)
  have ht := (analytic_det_frame (K_analytic k v hf)).continuousAt.eventually_ne hn
  have he := (analytic_det_frame (field_analytic hf hn)).continuousAt.eventually_ne hd
  filter_upwards [hf.eventually_analyticAt, hc, ht, he] with y hy hm hn' hd' σ hs
  obtain ⟨g, h, ⟨hg, T, hT, htg⟩, ⟨hh, S, hS, hsh⟩, hj⟩ := hm σ hs
  let F := fun t => f (y+t)
  have ha : AnalyticAt ℂ F 0 := hy.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero y)
  have h₁ : (K k (fun n => coeff v F n 0)).det ≠ 0 := by
    simpa only [F, coeff_shift, add_zero] using hn'
  have h₂ : (field k v F 0).det ≠ 0 := by simpa only [F, field_shift, add_zero] using hd'
  obtain ⟨hkg, hfg, eg⟩ := covariance ha hg hT htg h₁ h₂
  obtain ⟨_, _, eh⟩ := covariance ha hh hS hsh h₁ h₂
  have heq := map_form (σ := σ.toRingEquiv) hg hh hj hkg hfg u i j
  have hv' : σ.toRingEquiv ∘ v = v := funext fun a => σ.fix (hv a)
  have hu' : σ.toRingEquiv ∘ u = u := by ext; simp [u, Pi.single_apply]
  rw [hv', hu', eg, eh, show field k v F = _ from field_shift k v f y, form_shift] at heq
  exact heq

end Pade

/-- The second column represents the given scalar coordinate. Only
the projective connection is required to be rational. -/
theorem Projective.frame (h : Projective x f) (hf : AnalyticAt ℂ f 0) :
    ∃ R : Vec d → Mat 2, (∀ i j, AnalyticAt ℂ (fun t => R t i j) 0) ∧ (R 0).det ≠ 0 ∧
      (∀ᶠ t in 𝓝 0, R t 0 1 = f t ∧ R t 1 1 = 1) ∧
      ∀ l i j, RegularOverAlgebraics (fun t => x+t) (fun t => form R t (Pi.single l 1) i j) := by
  classical
  by_cases hn : ∀ᶠ t in 𝓝 0, f t = f 0
  · let A : Mat 2 := !![1, f 0; 0, 1]
    refine ⟨fun _ => A, fun _ _ => analyticAt_const, by simp [A, Matrix.det_fin_two],
      hn.mono (fun _ ht => ⟨ht.symm, rfl⟩), fun l i j => ?_⟩
    have hz (y v : Vec d) : derivativeAt (fun _ => A) y v = 0 := by ext; simp [derivativeAt]
    simpa [form, hz] using RegularOverAlgebraics.integerConstant (g := fun t => x+t) 0
  obtain ⟨w, n, hn, hne⟩ := exists_coeff_ne_zero hf hn
  let v : Vec d := fun i => (w i : ℂ)
  let c := fun i => coeff v f i 0
  have hex : ∃ k, 0 < k ∧ c k ≠ 0 := ⟨n, hn, hne⟩
  let k := Nat.find hex
  obtain ⟨hk, hc⟩ := Nat.find_spec hex
  have hs (i) (hi : 0 < i) (hl : i < k) : c i = 0 := not_ne_iff.mp (fun h => Nat.find_min hex hl ⟨hi, h⟩)
  have hd : (Pade.K k c).det ≠ 0 := by rw [Pade.det_K hs]; exact pow_ne_zero _ hc
  have he : (Pade.field k v f 0).det ≠ 0 := by
    change (Pade.frame k c).det ≠ 0
    rw [Pade.det_frame hk hs]
    exact hc
  have hv : ∀ i, IsAlgebraic ℚ (v i) :=
    fun i => mem_algebraicClosure_iff.mp (intCast_mem (algebraicClosure ℚ ℂ) (w i))
  refine ⟨Pade.field k v f, Pade.field_analytic hf hd, he, ?_, Pade.regular_form hf h hv hd he⟩
  refine .of_forall fun t => ?_
  change coeff v f 0 t = f t ∧ (1:ℂ) = 1
  simp [coeff]

end
end ZilberPink.Coordinates.FlagJets.Recenter
