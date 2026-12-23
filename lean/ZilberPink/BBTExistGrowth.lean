import ZilberPink.AlgebraicLocalAffine
import ZilberPink.ACYTaylor
import ZilberPink.OrbitTestDegree

/-!
# Powers of a point ideal and analytic growth
-/

/-!
## Local generators give analytic coordinates at a smooth point
-/

namespace ZilberPink.PrimeChart

open Coordinates ComplexGerms Filter Set
open scoped Topology
noncomputable section

variable {n d : ℕ} {P : Spec n} {x : Vec n} {hx : x ∈ locus P} {g : Fin d → Coord P}

theorem LocalGenerators.analytic_parameter (h : LocalGenerators P hx g) (hr : RegularAt (locus P) x d) :
    ∃ s : Vec d → Vec n, AnalyticAt ℂ s 0 ∧ s 0 = x ∧
      ∀ᶠ t in 𝓝 0, s t ∈ locus P ∧ readTuple P g (s t) = t := by
  obtain ⟨ψ,q,hψ,hq,hψ₀,hl,hr⟩ := hr
  let F := readTuple P g ∘ ψ
  have ha : AnalyticAt ℂ F 0 := (analytic_readTuple P g _).comp hψ
  have hz : F 0 = 0 := by
    funext i
    simp only [F,Function.comp_apply,hψ₀,readTuple,readCoord_eq P hx,Pi.zero_apply]
    exact h.1 i
  have hψt : Tendsto ψ (𝓝 0) (𝓝 x) := hψ₀ ▸ hψ.continuousAt.tendsto
  have hi : Function.Injective (fderiv ℂ F 0) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    apply (RegularAt.tangent_of_parametrization hψ hq hψ₀ (hl.mono fun _ h => h.2) hr).1
    rw [map_zero]
    funext i
    obtain ⟨A,hA,he⟩ := h.local_expression i
    have hh : (fun t => ψ t i) =ᶠ[𝓝 0] fun t => x i + ∑ j, A j (ψ t) * F t j := by
      filter_upwards [hψt.eventually he,hl] with t he ht
      exact sub_eq_iff_eq_add'.mp (he ht.1)
    have hu j : DifferentiableAt ℂ (fun t => A j (ψ t)) 0 := ((hA j).comp_of_eq hψ hψ₀).differentiableAt
    have hf j := (analyticAt_pi_iff.mp ha j).differentiableAt
    rw [← show fderiv ℂ (fun t => ψ t i) 0 v = fderiv ℂ ψ 0 v i from
      DFunLike.congr_fun (fderiv_apply hψ.differentiableAt i) v,hh.fderiv_eq,
      fderiv_const_add,fderiv_fun_sum (fun j _ => (hu j).fun_mul (hf j)),ContinuousLinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [fderiv_fun_mul (hu j) (hf j),fderiv_apply ha.differentiableAt j]
    simp [hv,show readTuple P g (ψ 0) = 0 from hz]
  let E := (LinearEquiv.ofBijective (fderiv ℂ F 0).toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt F E.toContinuousLinearMap 0 := ha.hasStrictFDerivAt
  let L := hd.localInverse F E 0
  have hL : AnalyticAt ℂ L 0 := hz ▸
    (hd.toOpenPartialHomeomorph F).analyticAt_symm' hd.mem_toOpenPartialHomeomorph_source
      ha hd.hasFDerivAt.fderiv
  have h₀ : L 0 = 0 := by simpa only [hz] using hd.localInverse_apply_image
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [h₀] using hL.continuousAt.tendsto
  refine ⟨ψ ∘ L,hψ.comp_of_eq hL h₀,(congrArg ψ h₀).trans hψ₀,?_⟩
  have he : ∀ᶠ t in 𝓝 0, F (L t) = t := hz ▸ hd.eventually_right_inverse
  exact ((ht.eventually hl).and he).mono fun _ h => ⟨h.1.1,h.2⟩

end
end ZilberPink.PrimeChart

/-!
## Polynomial jets detect vanishing up to the degree of a polynomial
-/

namespace ZilberPink.Coordinates.Jets

open Asymptotics Filter MvPolynomial
open scoped Topology

theorem polynomial_eq_zero_of_vanishing {d k : ℕ} {p : MvPolynomial (Fin d) ℂ}
    (hd : p.totalDegree ≤ k) (h : (fun x => eval x p) =O[𝓝 0] fun x => ‖x‖^(k+1)) : p = 0 := by
  have hf : AnalyticAt ℂ (fun x : Vec d => eval x p) 0 :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p
  obtain ⟨T,hT⟩ := hf
  have hz (i : ℕ) (v : Vec d) : T i (fun _ => v) = 0 := by
    rcases lt_or_ge i (k+1) with hi|hi
    · exact (vanishing_iff_taylor hT).mp h i hi v
    apply Fuchsian.line_taylor_eq_zero hT (q := OrbitDescent.onLine v p)
    · exact Eventually.of_forall fun a => by simp [Fuchsian.line,OrbitDescent.eval_onLine]
    exact ((OrbitDescent.degree_onLine v p).trans hd).trans_lt hi
  by_contra hn
  apply PrimeChart.frequently_eval_ne hn 0
  filter_upwards [hT.eventually_hasSum_sub] with x hx
  simp only [hz] at hx
  exact not_ne_iff.mpr (hx.unique hasSum_zero)

end ZilberPink.Coordinates.Jets

/-! ## Growth of elements of ideal powers -/

namespace ZilberPink.PrimeChart

open Coordinates Asymptotics Filter IsLocalRing
open scoped Topology
noncomputable section

variable {n d : ℕ} {P : Spec n} {x : Vec n} {hx : x ∈ locus P}
    {s : Vec d → Vec n} (hs : AnalyticAt ℂ s 0) (h₀ : s 0 = x)
    (hl : ∀ᶠ t in 𝓝 0, s t ∈ locus P)

include hs h₀ hl

private theorem growth_ideal (k : ℕ) {a : Coord P} (ha : a ∈ pointIdeal P hx ^ k) :
    (fun t => readCoord P a (s t)) =O[𝓝 0] fun t => ‖t‖^k := by
  have hf (b : Coord P) : AnalyticAt ℂ (fun t => readCoord P b (s t)) 0 :=
    (analytic_readCoord P b _).comp hs
  have hb {b : Coord P} (hb : b ∈ pointIdeal P hx) :
      (fun t => readCoord P b (s t)) =O[𝓝 0] fun t => ‖t‖ := by
    have hz : readCoord P b (s 0) = 0 := by rw [h₀,readCoord_eq P hx]; exact hb
    simpa only [hz,sub_zero] using (hf b).differentiableAt.isBigO_sub.norm_right
  induction k generalizing a with
  | zero => simpa only [pow_zero] using (hf a).continuousAt.tendsto.isBigO_one ℝ
  | succ k ih =>
    rw [pow_succ (pointIdeal P hx)] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro a ha b hb'
      apply ((ih ha).mul (hb hb')).congr' _ (Eventually.of_forall fun _ => (pow_succ _ _).symm)
      filter_upwards [hl] with t ht
      simp only [readCoord_eq P ht,map_mul]
    · intro a b ha hb'
      apply (ha.add hb').congr' _ .rfl
      filter_upwards [hl] with t ht
      simp only [readCoord_eq P ht,map_add]

theorem growth_local (k : ℕ) {a : Coord P}
    (ha : algebraMap (Coord P) (Local P hx) a ∈ maximalIdeal (Local P hx) ^ k) :
    (fun t => readCoord P a (s t)) =O[𝓝 0] fun t => ‖t‖^k := by
  let I := pointIdeal P hx
  let R := Local P hx
  have hm : I.map (algebraMap (Coord P) R) = maximalIdeal R := Localization.AtPrime.map_eq_maximalIdeal
  rw [← hm,← Ideal.map_pow] at ha
  obtain ⟨b,hb,hba⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff I.primeCompl R (I^k) a).mp ha
  have hf : ContinuousAt (fun t => readCoord P b (s t)) 0 := ((analytic_readCoord P b _).comp hs).continuousAt
  have hn : readCoord P b (s 0) ≠ 0 := by rw [h₀,readCoord_eq P hx]; exact hb
  have h := ((hf.inv₀ hn).tendsto.isBigO_one ℝ).mul (growth_ideal hs h₀ hl k hba)
  apply h.congr' _ (Eventually.of_forall fun _ => one_mul _)
  filter_upwards [hl,hf.eventually_ne hn] with t ht hne
  change (readCoord P b (s t))⁻¹ * readCoord P (b * a) (s t) = _
  rw [readCoord_eq P ht (b*a),map_mul,← readCoord_eq P ht b,← readCoord_eq P ht a,
    inv_mul_cancel_left₀ hne]

end
end ZilberPink.PrimeChart
