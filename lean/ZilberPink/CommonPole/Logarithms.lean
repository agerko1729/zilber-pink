import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import ZilberPink.CMExplicitNome
import ZilberPink.CommonPole.Disks
import ZilberPink.CommonPole.RationalGerms

/-!
# Analytic germs at a cusp

A finite family of analytic germs in one variable lies in the span of
germs of distinct orders. After rescaling, the limiting monomials
remain independent even upon allowing powers of a logarithm.
-/

namespace ZilberPink.IncidenceCount

open Filter Function Set
open scoped Topology
noncomputable section

/-- Factor the common order of the family, use a nonvanishing coordinate
as pivot and divide the remaining differences by the parameter. -/
theorem distinct_orders (N : ℕ) (g : Fin N → ℂ → ℂ) (hg : ∀ i, AnalyticAt ℂ (g i) 0) :
    ∃ (p : ℕ) (n : Fin p → ℕ) (U : Fin p → ℂ → ℂ), Injective n ∧
      (∀ j, AnalyticAt ℂ (U j) 0 ∧ U j 0 = 1) ∧
      ∀ i, ∃ a : Fin p → ℂ, ∀ᶠ t in 𝓝 (0 : ℂ), g i t = ∑ j, a j * t^(n j) * U j t := by
  induction N with
  | zero => exact ⟨0,Fin.val,g,Fin.val_injective,fun j => j.elim0,fun i => i.elim0⟩
  | succ N ih =>
    let G := fun t i => g i t
    have hG : AnalyticAt ℂ G 0 := analyticAt_pi_iff.mpr hg
    by_cases he : analyticOrderAt G 0 = ⊤
    · refine ⟨0,Fin.val,0,Fin.val_injective,fun j => j.elim0,fun i => ⟨0,?_⟩⟩
      filter_upwards [analyticOrderAt_eq_top.mp he] with t ht
      simpa [G] using congrFun ht i
    let m := analyticOrderNatAt G 0
    obtain ⟨B,hB,hb,h⟩ := hG.analyticOrderAt_ne_top.mp he
    obtain ⟨i,hi⟩ : ∃ i, B 0 i ≠ 0 := by
      contrapose! hb
      exact funext hb
    let u := fun t => B t i / B 0 i
    have hu : AnalyticAt ℂ u 0 := (analyticAt_pi_iff.mp hB i).div_const
    have hu₀ : u 0 = 1 := div_self hi
    let D := fun t j => B t j - B 0 j * u t
    have hD : AnalyticAt ℂ D 0 :=
      analyticAt_pi_iff.mpr fun j => (analyticAt_pi_iff.mp hB j).sub (analyticAt_const.mul hu)
    have hd : D 0 = 0 := by ext j;simp [D,hu₀]
    obtain ⟨H,hH,heq⟩ := hD.exists_eventuallyEq_sum_add_pow_mul 1
    have eh : ∀ᶠ t in 𝓝 (0:ℂ), D t = t • H t := by simpa [hd] using heq
    obtain ⟨p,n,U,hn,hU,hk⟩ := ih (fun j t => H t (i.succAbove j))
      (fun j => analyticAt_pi_iff.mp hH (i.succAbove j))
    have hs (l : Fin (N+1)) : ∃ a : Fin p → ℂ,
        ∀ᶠ t in 𝓝 (0:ℂ), D t l = t * ∑ j, a j * t^(n j) * U j t := by
      rcases i.eq_self_or_eq_succAbove l with rfl|⟨j,rfl⟩
      · refine ⟨0,Eventually.of_forall fun t => ?_⟩
        simp [D,u,mul_div_cancel₀ _ hi]
      obtain ⟨a,ha⟩ := hk j
      refine ⟨a,?_⟩
      filter_upwards [eh,ha] with t ht ht'
      rw [ht,Pi.smul_apply,smul_eq_mul,ht']
    let n' : Fin (p+1) → ℕ := Fin.cons m (fun j => m+1+n j)
    have hn' : Injective n' := Fin.cons_injective_iff.mpr ⟨by rintro ⟨j,hj⟩;dsimp at hj;omega,
      fun x y h => hn (Nat.add_left_cancel h)⟩
    refine ⟨p+1,n',Fin.cons u U,hn',Fin.cases ⟨hu,hu₀⟩ hU,?_⟩
    intro l
    obtain ⟨a,ha⟩ := hs l
    refine ⟨Fin.cons (B 0 l) a,?_⟩
    filter_upwards [h,ha] with t ht hta
    have e : g l t = t^m * B t l := by simpa [G,m] using congrFun ht l
    change B t l - B 0 l * u t = _ at hta
    rw [e,sub_eq_iff_eq_add'.mp hta,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,n',mul_add,Finset.mul_sum,pow_add,pow_one]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ => by ring)

private theorem sparse_zero {p : ℕ} {n : Fin p → ℕ} (hn : Injective n) (a : Fin p → ℂ)
    {S : Set ℂ} (hs : S.Infinite) (ha : ∀ z ∈ S, ∑ i, a i * z^(n i) = 0) (i : Fin p) : a i = 0 := by
  let P := ∑ j, Polynomial.monomial (n j) (a j)
  have he : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hs.mono fun z hz => ?_
    change P.eval z = 0
    simpa only [P,Polynomial.eval_finsetSum,Polynomial.eval_monomial] using ha z hz
  simpa [P,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,hn.eq_iff] using
    congrArg (fun q : Polynomial ℂ => q.coeff (n i)) he

/-- Pull back along the exponential. Its infinite fibers separate
powers of the logarithm. Its infinite image separates powers of z. -/
theorem independent_log {p k : ℕ} {n : Fin p → ℕ} (hn : Injective n)
    {a : Fin k → Fin p → ℂ}
    (he : ∀ᶠ z in 𝓝 (1:ℂ), ∑ l, (∑ j, a l j * z^(n j)) * (Complex.log z)^l.val = 0) :
    ∀ l j, a l j = 0 := by
  let F := fun t : ℂ => ∑ l, (∑ j, a l j * (Complex.exp t)^(n j)) * t^l.val
  have hF : AnalyticOnNhd ℂ F univ := fun _ _ => Finset.analyticAt_fun_sum _ fun l _ =>
    (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_cexp.pow (n j))).mul
      (analyticAt_id.pow l.val)
  have e : ∀ᶠ t in 𝓝 (0:ℂ), F t = 0 := by
    have ht : Tendsto Complex.exp (𝓝 (0:ℂ)) (𝓝 1) := by simpa using Complex.continuous_exp.tendsto 0
    have hi : Tendsto Complex.im (𝓝 (0:ℂ)) (𝓝 0) := Complex.continuous_im.tendsto 0
    filter_upwards [ht.eventually he, hi.eventually (lt_mem_nhds (neg_neg_of_pos Real.pi_pos)),
      hi.eventually (gt_mem_nhds Real.pi_pos)] with t h h₁ h₂
    rwa [Complex.log_exp h₁ h₂.le] at h
  have h (t : ℂ) : F t = 0 := hF.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_univ (mem_univ 0) e (mem_univ t)
  intro l
  apply sparse_zero hn (a l) (finite_singleton (0:ℂ)).infinite_compl
  intro z hz
  let t := fun m : ℕ => Complex.log z + m*(2*(Real.pi:ℂ)*Complex.I)
  have ht : Injective t := by
    intro x y e
    have hc : (2*(Real.pi:ℂ)*Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
    exact Nat.cast_injective (mul_right_cancel₀ hc (add_left_cancel e))
  refine sparse_zero Fin.val_injective (fun l => ∑ j, a l j * z^(n j)) (infinite_range_of_injective ht) ?_ l
  rintro _ ⟨m,rfl⟩
  have hm : Complex.exp (t m) = z := by
    unfold t
    rw [Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,mul_one,Complex.exp_log hz]
  simpa only [F,hm] using h (t m)

end
end ZilberPink.IncidenceCount

/-!
# Uniform relative estimates on rescaled cusp disks

Rescale the analytic germs by their distinct orders. The coefficients
of the resulting family absorb all powers of the parameter. Thus
the central fiber is independent even when the original coefficients
vary arbitrarily with the parameter or the original germs are dependent.
-/

namespace ZilberPink.IncidenceCount

open Filter Metric Coordinates
open scoped Topology
noncomputable section

variable {I : Type*} [Fintype I] {k p : ℕ}

/-- The logarithm has its usual branch near one. -/
def logValue (g : I → ℂ → ℂ) (c : I → Fin k → ℂ) (s z : ℂ) :=
  ∑ i, ∑ l, c i l * (Complex.log z)^l.val * g i (s*z)

private def model (n : Fin p → ℕ) (U : Fin p → ℂ → ℂ) (i : Fin (k*p)) (v : ℂ × ℂ) :=
  let b := finProdFinEquiv.symm i
  (v.2 ^ n b.2 * U b.2 (v.1*v.2)) * (Complex.log v.2)^b.1.val

private theorem model_value (n : Fin p → ℕ) (U : Fin p → ℂ → ℂ) (a : Vec (k*p)) (s z : ℂ) :
    value (model n U) a s z =
      ∑ l : Fin k, (∑ j, a (finProdFinEquiv (l,j)) * z^(n j) * U j (s*z)) * (Complex.log z)^l.val := by
  rw [value,← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  simp only [model,Equiv.symm_apply_apply,Finset.sum_mul,mul_assoc]

private theorem model_bound (n : Fin p → ℕ) (U : Fin p → ℂ → ℂ) (hn : Function.Injective n)
    (hU : ∀ j, AnalyticAt ℂ (U j) 0 ∧ U j 0 = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ s : ℂ, ‖s‖ < δ → ∀ a : Vec (k*p), a ≠ 0 → Relative (value (model n U) a s) 1 δ M C := by
  apply uniform_disk_family
  · intro i
    let b := finProdFinEquiv.symm i
    have h : AnalyticAt ℂ (fun v : ℂ × ℂ => U b.2 (v.1*v.2)) (0,1) :=
      (hU b.2).1.comp_of_eq (analyticAt_fst.mul analyticAt_snd) (by simp)
    exact ((analyticAt_snd.pow (n b.2)).mul h).mul
      ((analyticAt_snd.clog Complex.one_mem_slitPlane).pow b.1.val)
  intro a he
  simp only [model_value,zero_mul,fun j => (hU j).2,mul_one] at he
  have h := independent_log hn (a:=fun l j => a (finProdFinEquiv (l,j))) he
  funext i
  obtain ⟨⟨l,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  exact h l j

theorem Relative.congr {F G : ℂ → ℂ} {z₀ : ℂ} {δ C : ℝ} {M : ℕ} (h : Relative F z₀ δ M C)
    (he : Set.EqOn F G (ball z₀ δ)) : Relative G z₀ δ M C := by
  obtain ⟨S,hs,h⟩ := h
  refine ⟨S,hs,fun z hz w hw hh => ?_⟩
  rw [←he hz,←he hw]
  exact h z hz w hw hh

/-- All coefficients, including those of logarithmic terms, can
depend arbitrarily on the scale s. The vanishing alternative is on
the entire common disk. -/
theorem uniform_cusp (g : I → ℂ → ℂ) (hg : ∀ i, AnalyticAt ℂ (g i) 0) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, ‖s‖ < δ → ∀ c : I → Fin k → ℂ,
      AnalyticOnNhd ℂ (logValue g c s) (ball 1 δ) ∧
      ((∀ z ∈ ball 1 δ, logValue g c s z = 0) ∨ Relative (logValue g c s) 1 δ M C) := by
  classical
  let e := Fintype.equivFin I
  obtain ⟨p,n,U,hn,hU,h⟩ := distinct_orders _ (fun i => g (e.symm i)) (fun i => hg (e.symm i))
  have ha (i : I) : ∃ a : Fin p → ℂ, ∀ᶠ t in 𝓝 (0:ℂ), g i t = ∑ j, a j*t^(n j)*U j t := by
    simpa using h (e i)
  choose a ha using ha
  have h₁ : Tendsto (fun v : ℂ × ℂ => v.1*v.2) (𝓝 (0,1)) (𝓝 (0:ℂ)) := by
    simpa using (continuous_fst.mul continuous_snd).tendsto ((0,1):ℂ × ℂ)
  have h₂ : ∀ᶠ v : ℂ × ℂ in 𝓝 (0,1), AnalyticAt ℂ Complex.log v.2 :=
    (continuous_snd.tendsto ((0,1):ℂ × ℂ)).eventually
      (analyticAt_clog Complex.one_mem_slitPlane).eventually_analyticAt
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (h₂.and (h₁.eventually
    (eventually_all.mpr fun i => (hg i).eventually_analyticAt.and (ha i))))
  obtain ⟨d,hd,M,C,hC,hv⟩ := model_bound (k:=k) n U hn hU
  refine ⟨min d r,lt_min hd hr,M,C,hC,?_⟩
  intro s hs c
  have hz (z : ℂ) (h : z ∈ ball 1 (min d r)) : dist (s,z) (0,1) < r :=
    max_lt (by rw [dist_zero_right];exact hs.trans_le (min_le_right ..)) (h.trans_le (min_le_right ..))
  constructor
  · intro z h
    obtain ⟨hl,hg⟩ := hr' (hz z h)
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun l _ =>
      (analyticAt_const.mul (hl.pow l.val)).mul ((hg i).1.comp_of_eq (analyticAt_const.mul analyticAt_id) rfl)
  let b : Vec (k*p) := fun m =>
    let q := finProdFinEquiv.symm m
    ∑ i, c i q.1 * a i q.2 * s^(n q.2)
  have hb : Set.EqOn (logValue g c s) (value (model n U) b s) (ball 1 (min d r)) := by
    intro z h
    have he (i : I) : g i (s*z) = ∑ j, a i j*(s*z)^(n j)*U j (s*z) := ((hr' (hz z h)).2 i).2
    rw [logValue,Finset.sum_comm,model_value]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [he,mul_pow,b,Equiv.symm_apply_apply,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  by_cases hn : b = 0
  · exact Or.inl (fun z h => by rw [hb h,hn];simp [value])
  exact Or.inr (((hv s (hs.trans_le (min_le_left ..)) b hn).mono (min_le_left ..) le_rfl le_rfl).congr hb.symm)

end
end ZilberPink.IncidenceCount

/-! Uniform analytic charts for finitely many cusp periods. -/

namespace ZilberPink.IncidenceCount

open Filter Metric Legendre.CM
open scoped Topology
noncomputable section
variable {q₀ : ℕ}

def cuspModel (p : Fin q₀ → ℕ) (g : Fin q₀ → ℂ → ℂ) (s z : ℂ) (i : Fin q₀) : ℂ :=
  ((p i:ℂ)*(Complex.log s + Complex.log z) + g i (s*z)) / Node.κ

variable {L : ℕ}

/-- The two logarithms are independent formal variables in the
expansion, so its support is independent of the scale. -/
private def symbol (p : Fin q₀ → ℕ) (e : Box q₀ L) : MvPolynomial (Fin (q₀+2)) ℂ :=
  let X (i : Fin q₀) := (MvPolynomial.C (p i:ℂ)*(MvPolynomial.X (0 : Fin (q₀+1)).succ + MvPolynomial.X 0) +
    MvPolynomial.X i.succ.succ) * MvPolynomial.C Node.κ⁻¹
  ∏ i, X i ^ (e i).val

private def arguments (g : Fin q₀ → ℂ → ℂ) (s z : ℂ) : Fin (q₀+2) → ℂ :=
  Fin.cons (Complex.log z) (Fin.cons (Complex.log s) (fun i => g i (s*z)))

private theorem eval_symbol (p : Fin q₀ → ℕ) (e : Box q₀ L) (g : Fin q₀ → ℂ → ℂ) (s z : ℂ) :
    MvPolynomial.eval (arguments g s z) (symbol p e) = mon (cuspModel p g s z) e := by
  simp only [symbol,map_prod,map_pow,map_mul,map_add,MvPolynomial.eval_C,MvPolynomial.eval_X,
    arguments,Fin.cons_zero,Fin.cons_succ,mon,cuspModel,div_eq_mul_inv]

/-- The radius and comparison bounds are uniform over the specified
degrees and all scales for which the form germs are independent. -/
theorem cusp_charts (p : Fin q₀ → ℕ) (g : Fin q₀ → ℂ → ℂ) (hg : ∀ i, AnalyticAt ℂ (g i) 0) (Λ : Finset ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M C, ∀ s : ℂ, ‖s‖ < δ → ∀ L ∈ Λ,
      (∀ c : Box q₀ L → ℂ, (∀ᶠ z in 𝓝 1, form (cuspModel p g s) c z = 0) → c = 0) →
      Chart (cuspModel p g s) L 1 δ M C := by
  classical
  let S := Λ.biUnion fun L => Finset.univ.biUnion (fun e : Box q₀ L => (symbol p e).support)
  let k := S.sup (fun d => d 0) + 1
  let ord (d : S) : Fin k := ⟨d.val 0, Nat.lt_succ_of_le (Finset.le_sup (f:=fun d => d 0) d.property)⟩
  let G (d : S) (t : ℂ) := ∏ i : Fin q₀, g i t ^ d.val i.succ.succ
  have hG (d : S) : AnalyticAt ℂ (G d) 0 :=
    Finset.analyticAt_fun_prod _ fun i _ => (hg i).pow _
  obtain ⟨δ,hδ,M,C,hC,hv⟩ := uniform_cusp G hG k
  refine ⟨δ,hδ,M,C,?_⟩
  intro s hs L hL hi
  have hx (e : Box q₀ L) (z : ℂ) : mon (cuspModel p g s z) e =
      ∑ d : S, (symbol p e).coeff d.val * (Complex.log z)^(ord d).val *
        (Complex.log s)^d.val 1 * G d (s*z) := by
    have ht : (symbol p e).support ⊆ S := fun d hd =>
      Finset.mem_biUnion.mpr ⟨L,hL,Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,hd⟩⟩
    rw [←eval_symbol,MvPolynomial.eval_eq',Finset.sum_subset ht,←Finset.sum_coe_sort]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
      simp only [arguments,Fin.cons_zero,Fin.cons_succ,G,ord,mul_assoc]
      rfl
    intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd,zero_mul]
  have H (c : Box q₀ L → ℂ) : AnalyticOnNhd ℂ (form (cuspModel p g s) c) (ball 1 δ) ∧
      (c = 0 ∨ Relative (form (cuspModel p g s) c) 1 δ M C) := by
    let b (d : S) (l : Fin k) := if l = ord d then
      (∑ e, c e * (symbol p e).coeff d.val) * (Complex.log s)^d.val 1 else 0
    have he : form (cuspModel p g s) c = logValue G b s := by
      funext z
      simp only [form,hx,Finset.mul_sum,logValue,b,ite_mul,zero_mul,Finset.sum_ite_eq',
        Finset.mem_univ,if_true,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    obtain ⟨ha,hr⟩ := hv s hs b
    rw [←he] at ha hr
    exact ⟨ha,hr.imp_left fun hz => hi c (Metric.eventually_nhds_iff.mpr ⟨δ,hδ,hz⟩)⟩
  exact ⟨fun c => (H c).1,fun c hc => (H c).2.resolve_left hc,hC⟩

end
end ZilberPink.IncidenceCount

/-! Use a logarithmic coordinate on a moving disk near the common cusp. -/

namespace ZilberPink.IncidenceCount

open Legendre Legendre.CM Legendre.CM.Node Filter
open scoped Topology
noncomputable section
variable {q₀ : ℕ}

private theorem logBound {s : ℂ} (hs : s ≠ 0) (ht : ‖s‖ ≤ 1) : ‖Complex.log s‖ ≤ ‖s‖⁻¹+4 := by
  have hp : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hl : |Real.log ‖s‖| ≤ ‖s‖⁻¹ := by
    rw [abs_of_nonpos (Real.log_nonpos hp.le ht),←Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hp)]
  have ha : |s.arg| ≤ 4 := (Complex.abs_arg_le_pi _).trans Real.pi_le_four
  exact (Complex.norm_le_abs_re_add_abs_im (Complex.log s)).trans
    (show |(Complex.log s).re| + |(Complex.log s).im| ≤ ‖s‖⁻¹ + 4 by
      rw [Complex.log_re,Complex.log_im];exact add_le_add hl ha)

def CuspParam (a : Fin q₀ → ℂ → ℂ) (p : Fin q₀ → ℕ) : Prop :=
  ∀ i, ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
    ∀ᶠ s in 𝓝 0, ∀ τ : ℂ, s ≠ 0 → q τ = s^(p i)*Complex.exp (g s) →
      1 ≤ τ.im ∧ Delta.J τ + 768 = a i (s⁻¹)

theorem cusp_periods {p : Fin q₀ → ℕ} {a : Fin q₀ → ℂ → ℂ} (hp : CuspParam a p) :
    ∃ g : Fin q₀ → ℂ → ℂ, (∀ i, AnalyticAt ℂ (g i) 0) ∧
    ∃ M δ : ℝ, 0 < δ ∧ ∀ s z : ℂ, s ≠ 0 → ‖s‖ < δ → ‖z-1‖ < δ → ∀ i,
      let τ := ((p i:ℂ)*(Complex.log s + Complex.log z) + g i (s*z))/κ
      1 ≤ τ.im ∧ ‖τ‖ ≤ (p i:ℝ)*(5+‖s‖⁻¹)+M ∧ Delta.J τ + 768 = a i ((s*z)⁻¹) := by
  choose g hg h using hp
  obtain ⟨K,hK⟩ := Finite.exists_le (fun i => ‖g i 0‖)
  let M := K+1
  have hh : ∀ᶠ t in 𝓝 (0:ℂ), ∀ i, ‖g i t‖ ≤ M ∧
      ∀ τ : ℂ, t ≠ 0 → q τ = t^(p i)*Complex.exp (g i t) → 1 ≤ τ.im ∧ Delta.J τ + 768 = a i (t⁻¹) := by
    refine eventually_all.mpr fun i => ?_
    have hl := (hg i).continuousAt.norm.eventually_lt continuousAt_const (show ‖g i 0‖ < M from (hK i).trans_lt (lt_add_one K))
    exact (hl.and (h i)).mono fun _ ht => ⟨ht.1.le,ht.2⟩
  have hz : ∀ᶠ z in 𝓝 (1:ℂ), z ≠ 0 ∧ ‖Complex.log z‖ ≤ 1 ∧ ‖z‖ < 2 := by
    have hf : ContinuousAt Complex.log (1:ℂ) := (analyticAt_id.clog (by simp)).continuousAt
    filter_upwards [eventually_ne_nhds one_ne_zero,
      hf.norm.eventually_lt continuousAt_const (by simp : ‖Complex.log 1‖ < 1),
      continuousAt_id.norm.eventually_lt continuousAt_const (by simp : ‖(1:ℂ)‖ < 2)] with z h₁ h₂ h₃
    exact ⟨h₁,h₂.le,h₃⟩
  obtain ⟨r,hr,ht⟩ := Metric.eventually_nhds_iff.mp hh
  obtain ⟨v,hv,hu⟩ := Metric.eventually_nhds_iff.mp hz
  refine ⟨g,hg,M,min (min 1 (r/2)) v,by positivity,fun s z hs h₁ h₂ i => ?_⟩
  obtain ⟨he,hlog,hz'⟩ := hu (show dist z 1 < v by rw [dist_eq_norm];exact h₂.trans_le (min_le_right ..))
  have hi : ‖s‖ < 1 ∧ ‖s‖ < r/2 := lt_min_iff.mp (h₁.trans_le (min_le_left ..))
  have hk : dist (s*z) 0 < r := by
    rw [dist_zero_right,norm_mul]
    nlinarith [norm_nonneg s]
  let τ := ((p i:ℂ)*(Complex.log s + Complex.log z) + g i (s*z))/κ
  have he' : q τ = (s*z)^(p i)*Complex.exp (g i (s*z)) := by
    unfold τ
    rw [q_exp,mul_div_cancel₀ _ κ_ne,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_add,Complex.exp_log hs,Complex.exp_log he]
  obtain ⟨hsmall,hj⟩ := ht hk i
  obtain ⟨hτ,hj⟩ := hj τ (mul_ne_zero hs he) he'
  refine ⟨hτ,?_,hj⟩
  have hκ : 1 ≤ ‖κ‖ := by
    simp [κ,Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le]
    linarith [Real.pi_gt_d2]
  rw [norm_div]
  refine (div_le_self (norm_nonneg _) hκ).trans ?_
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_natCast]
  gcongr
  linarith [norm_add_le (Complex.log s) (Complex.log z),logBound hs hi.1.le]

end
end ZilberPink.IncidenceCount

/-! Uniform period charts for common poles near infinity. -/

namespace ZilberPink.IncidenceCount

open Legendre Filter Metric
open scoped Topology
noncomputable section
variable {q₀ : ℕ}

theorem fits_cusp {p : Fin q₀ → ℕ} {a : Fin q₀ → ℂ → ℂ}
    (hg : CuspParam a p) (hi : GermFree a) (Λ : Finset ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∃ (R : ℝ) (M : ℕ) (C : ℝ), ∀ c : ℂ, R < ‖c‖ →
      Fits a Λ M C {y | ‖y-c‖ ≤ r*‖c‖} := by
  obtain ⟨g,hg,P,D,hD,hP⟩ := cusp_periods hg
  obtain ⟨d,hd,M,A,hA⟩ := cusp_charts p g hg Λ
  let δ := min (min d D) 1 / 4
  have h₀ : 0 < δ := by unfold δ;positivity
  have h₁ : 4*δ ≤ 1 ∧ 4*δ ≤ d ∧ 4*δ ≤ D := by
    rw [show 4*δ = min (min d D) 1 by unfold δ;ring]
    exact ⟨min_le_right ..,(min_le_left ..).trans (min_le_left ..),(min_le_left ..).trans (min_le_right ..)⟩
  let K := ∑ i, p i
  let C := max (10+10*(K:ℝ)+|P|) A
  have hc' : 10+10*(K:ℝ)+|P| ≤ C := le_max_left ..
  have hC : 10 ≤ C := by linarith [Nat.cast_nonneg (α:=ℝ) K,abs_nonneg P]
  refine ⟨δ/2,by positivity,δ⁻¹,M,C,fun c hc => ?_⟩
  have hn : 0 < ‖c‖ := (inv_pos.mpr h₀).trans hc
  have hc₀ := norm_pos_iff.mp hn
  let s := c⁻¹
  have hs : s ≠ 0 := inv_ne_zero hc₀
  have hs' : ‖s‖ < δ := by rw [show ‖s‖ = ‖c‖⁻¹ by simp [s],inv_lt_comm₀ hn h₀];exact hc
  let t := fun z : ℂ => (s*z)⁻¹
  have ht : AnalyticAt ℂ t 1 := (analyticAt_const.mul analyticAt_id).inv (by simpa)
  have ht' : ¬ ∀ᶠ z in 𝓝 (1:ℂ), t z = t 1 := by
    intro h
    have he : ∀ᶠ z in 𝓝 (1:ℂ), z = 1 := h.mono fun z hz => mul_left_cancel₀ hs (inv_injective hz)
    obtain ⟨z,he,hn⟩ := ((he.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a:=(1:ℂ)) (s:={1}ᶜ))).exists
    exact hn he
  have hp : ∀ᶠ z in 𝓝 (1:ℂ), ∀ i, 0 < (cuspModel p g s z i).im ∧
      Delta.J (cuspModel p g s z i)+768 = a i (t z) := by
    filter_upwards [ball_mem_nhds _ hD] with z hz i
    obtain ⟨hj,_,he⟩ := hP s z hs (by linarith) (by simpa [mem_ball,dist_eq_norm] using hz) i
    exact ⟨zero_lt_one.trans_le hj,he⟩
  let τ := fun z : ℂ => cuspModel p g s (1+(δ:ℂ)*z)
  have hch (L : ℕ) (hL : L ∈ Λ) : Chart τ L 0 3 M C := by
    have h := hA s (by linarith) L hL (forms_independent (fun _ he => hi ht ht' hp he))
    exact (h.scale h₀ (by linarith)).mono le_rfl le_rfl (le_max_right ..)
  let Y := {y | ‖y-c‖ ≤ δ/2*‖c‖}
  have hsize (y : ℂ) (hy : y ∈ Y) : ‖c‖ ≤ 2*‖y‖ ∧ ‖y‖ ≤ 2*‖c‖ := by
    change ‖y-c‖ ≤ _ at hy
    have he := norm_sub_norm_le c y
    rw [norm_sub_rev] at he
    have he' := norm_sub_norm_le y c
    constructor <;> nlinarith only [hy,he,he',h₁.1,hn]
  have hy₀ (y : ℂ) (hy : y ∈ Y) : y ≠ 0 := norm_pos_iff.mp (by linarith [(hsize y hy).1])
  have hδ : (δ:ℂ) ≠ 0 := by exact_mod_cast h₀.ne'
  let u := fun y : ℂ => (c-y)/(y*(δ:ℂ))
  have hu (y : ℂ) (hy : y ∈ Y) : ‖u y‖ ≤ 1 := by
    unfold u
    have hpos := norm_pos_iff.mpr (hy₀ y hy)
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg h₀.le,div_le_one (by positivity),norm_sub_rev]
    change ‖y-c‖ ≤ _ at hy
    nlinarith [(hsize y hy).1]
  refine ⟨by linarith,τ,u,hch,hu,?_,?_⟩
  · intro y hy i
    have hk : ‖(1+(δ:ℂ)*u y)-1‖ < D := by
      rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg h₀.le]
      nlinarith [hu y hy]
    obtain ⟨hv,hb,he⟩ := hP s (1+(δ:ℂ)*u y) hs (by linarith) hk i
    have hl : (s*(1+(δ:ℂ)*u y))⁻¹ = y := by
      rw [show s*(1+(δ:ℂ)*u y) = y⁻¹ by unfold s u;field_simp [hy₀ y hy];ring,inv_inv]
    rw [hl] at he
    refine ⟨(inv_le_one_of_one_le₀ (by linarith)).trans hv,hb.trans ?_,he⟩
    rw [show ‖s‖⁻¹ = ‖c‖ by simp [s]]
    have hK : p i ≤ K := Finset.single_le_sum (fun j _ => Nat.zero_le (p j)) (Finset.mem_univ i)
    have hv' : (p i:ℝ)*(5+‖c‖) ≤ K*(5+2*‖y‖) :=
      mul_le_mul (Nat.cast_le.mpr hK) (by linarith [(hsize y hy).1]) (by positivity) (by positivity)
    nlinarith [norm_nonneg y,le_abs_self P,abs_nonneg P,Nat.cast_nonneg (α:=ℝ) K,
      mul_le_mul_of_nonneg_right hc' (show 0 ≤ 1+‖y‖ by positivity)]
  intro i hi' j hj'
  have e : i-j = i*(j/c)*(δ:ℂ)*(u j-u i) := by
    unfold u;field_simp [hy₀ i hi',hy₀ j hj'];ring
  have v : ‖j/c‖ ≤ 2 := by rw [norm_div,div_le_iff₀ hn];exact (hsize j hj').2
  rw [e,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg h₀.le,norm_sub_rev (u j)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ‖i‖*2*1 := by gcongr;linarith
    _ ≤ _ := by nlinarith [norm_nonneg i]

end
end ZilberPink.IncidenceCount
