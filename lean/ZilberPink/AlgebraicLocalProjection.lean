import ZilberPink.AlgebraicLocalGenerators
import ZilberPink.InjectiveSection

/-!
# Local generators give an injective linear projection

Write the coordinate differences as linear combinations with holomorphic
coefficients. Replacing those combinations by their differentials changes
coordinates by a map whose derivative at the center is the identity.
-/

namespace ZilberPink.PrimeChart

open Coordinates MvPolynomial
noncomputable section

variable {n : ℕ}
open Set Filter
open scoped Topology
variable {d : ℕ} {P : Spec n} {x : Vec n} {hx : x ∈ locus P} {g : Fin d → Coord P}

theorem LocalGenerators.local_expression (h : LocalGenerators P hx g) (i : Fin n) :
    ∃ A : Fin d → Vec n → ℂ, (∀ j, AnalyticAt ℂ (A j) x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ locus P → y i - x i = ∑ j, A j y * readCoord P (g j) y := by
  let v := coords P i - algebraMap ℂ (Coord P) (x i)
  have hv {y : Vec n} (hy : y ∈ locus P) : character P hy v = y i - x i := by
    simp [v]
  have hz : v ∈ pointIdeal P hx := (hv hx).trans (sub_self _)
  obtain ⟨s,hs,ht⟩ := h.2 v hz
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Coord P)).mp ht
  have hn : readCoord P s x ≠ 0 := by rwa [readCoord_eq P hx]
  refine ⟨fun j y => readCoord P (c j) y / readCoord P s y,
    fun j => (analytic_readCoord _ _ _).div (analytic_readCoord _ _ _) hn,?_⟩
  filter_upwards [(analytic_readCoord P s x).continuousAt.eventually_ne hn] with y hy hm
  have he := congrArg (character P hm) hc
  simp only [smul_eq_mul,map_sum,map_mul,hv hm] at he
  simp only [← readCoord_eq P hm] at he
  simp only [div_mul_eq_mul_div,← Finset.sum_div,he,mul_div_cancel_left₀ _ hy]

private theorem projection {S : Set (Vec n)} {A : Fin n → Fin d → Vec n → ℂ}
    {F : Vec n → Vec d} (ha : ∀ i j, AnalyticAt ℂ (A i j) x) (hf : AnalyticAt ℂ F x) (hz : F x = 0)
    (he : ∀ᶠ y in 𝓝 x, y ∈ S → ∀ i, y i - x i = ∑ j, A i j y * F y j) :
    ∃ U ∈ 𝓝 x, InjOn (fderiv ℂ F x) (S ∩ U) := by
  let G := fun y i => ∑ j, A i j y * F y j
  have hb := analyticAt_pi_iff.mp hf
  have hg : AnalyticAt ℂ G x := analyticAt_pi_iff.mpr fun i =>
    Finset.analyticAt_fun_sum _ fun j _ => (ha i j).mul (hb j)
  let D := fderiv ℂ G x
  have hd (v : Vec n) (i : Fin n) : D v i = ∑ j, A i j x * fderiv ℂ F x v j := by
    change fderiv ℂ G x v i = _
    rw [← show fderiv ℂ (fun y => G y i) x v = fderiv ℂ G x v i from
      DFunLike.congr_fun (fderiv_apply hg.differentiableAt i) v]
    unfold G
    rw [fderiv_fun_sum (fun j _ => ((ha i j).fun_mul (hb j)).differentiableAt),
      ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_fun_mul (ha i j).differentiableAt (hb j).differentiableAt,
      fderiv_apply hf.differentiableAt j]
    simp [hz]
  let T := fun y => y - G y + D y
  have ht : AnalyticAt ℂ T x := (analyticAt_id.sub hg).add (D.analyticAt _)
  have hi : Function.Injective (fderiv ℂ T x) := by
    have hh : HasFDerivAt T (ContinuousLinearMap.id ℂ (Vec n) - D + D) x :=
      ((hasFDerivAt_id x).sub hg.differentiableAt.hasFDerivAt).add D.hasFDerivAt
    rw [hh.fderiv,sub_add_cancel]
    exact Function.injective_id
  obtain ⟨L,U,hU,hL⟩ := exists_injective_projection ht hi
  refine ⟨_,inter_mem hU he,fun y hy z hz' hyz => hL hy.2.1 hz'.2.1 (congrArg L ?_)⟩
  have ht' {w : Vec n} (h : ∀ i, w i - x i = ∑ j, A i j w * F w j) : T w = x + D w := by
    have hw : w - x = G w := funext h
    simp [T,← hw]
  rw [ht' (hy.2.2 hy.1),ht' (hz'.2.2 hz'.1)]
  exact congrArg (x + ·) (funext fun i => by rw [hd,hd,hyz])

theorem LocalGenerators.exists_projection (h : LocalGenerators P hx g) :
    ∃ π : Vec n →L[ℂ] Vec d, ∃ U ∈ 𝓝 x, InjOn π (locus P ∩ U) := by
  choose A ha he using h.local_expression
  let F := fun y j => readCoord P (g j) y
  have hz : F x = 0 := funext fun j => (readCoord_eq P hx _).trans (h.1 j)
  have hf : AnalyticAt ℂ F x := analyticAt_pi_iff.mpr fun j => analytic_readCoord P (g j) x
  exact ⟨_,projection ha hf hz ((eventually_all.mpr he).mono fun _ hy hm i => hy i hm)⟩

end
end ZilberPink.PrimeChart
