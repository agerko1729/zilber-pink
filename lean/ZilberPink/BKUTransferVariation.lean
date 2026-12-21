import ZilberPink.BKUTransferTangent
import ZilberPink.BKUMatchImplicit

/-!
# A deformation of one filtered map gives a symmetry of the common summand
-/

namespace ZilberPink.CurveMatch

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian
open scoped Matrix.Norms.Frobenius
variable {r n : ℕ} {P Q : Finset ℂ} {A : ℂ → Mat r} {B : ℂ → Mat n}

open DiskFlow
variable {U : ℂ → Mat r} {W : ℂ → Mat n} {x y : ℂ} {i : Fin n} {j : Fin r}

variable {a : Fin r → ℤ} {b : Fin n → ℤ} {L : ℂ → Retract.Rect n r} {f : ℂ × ℂ → ℂ}
variable (ha : Regular P A) (hb : Regular Q B) (hc : ∀ z ∉ P, AnalyticAt ℂ A z)
    (hx : x ∉ P) (hy : y ∉ Q)
    (hu : AnalyticAt ℂ U x) (hw : AnalyticAt ℂ W y)
    (hU : ∀ᶠ t in 𝓝 x, Fundamental A U t) (hW : ∀ᶠ t in 𝓝 y, Fundamental B W t)

include hU hW in
/-- Only the forward map is deformed. The reverse map is
used along the original germ at parameter zero. -/
theorem supported_infinitesimal (hij : b i < a j) (hL : AnalyticAt ℂ L 0)
    (hf : AnalyticAt ℂ f (0,0)) (h₀ : f (0,0) = x) (h₁ : ∀ᶠ s in 𝓝 0, f (s,0) = x+s)
    (hk : AnalyticAt ℂ (tracked U W L y f) (0,0))
    (R : Retract.Rect r n) (E : Mat n) (hE : L 0 * R = E) (hEE : E*E = E)
    (hJ : ∀ᶠ t in 𝓝 0, Respects b a (frame W U (y+t) (f (0,t)) R))
    (hn : frame W W y y E * B y * frame W W y y E ∉ parabolicSpace b 1)
    (hp : (B y * tracked U W L y f (0,0)) i j ≠ 0) (hcB : AnalyticAt ℂ B y)
    (hr : ∀ᶠ p in 𝓝 (0,0), Respects a b (tracked U W L y f p)) :
    ∃ S : Mat n, frame W W y y (E*S*E) ∉ parabolicSpace b 1 ∧
      ∀ᶠ t in 𝓝 y, ∃ c : ℂ, frame W W t t E * (frame W W t t S - c • B t) * frame W W t t E ∈
        parabolicSpace b 1 := by
  let S := deriv L 0 * R
  let D := fun t => frame W W (y+t) (y+t) E
  let M := fun t => frame W W (y+t) (y+t) S
  let T := fun t => tracked U W L y f (0,t)
  let g := fun t => f (0,t)
  let d := fun t => deriv (fun s => f (s,t)) 0
  have ha : AnalyticAt ℂ g 0 := hf.comp (analyticAt_const.prod analyticAt_id)
  have hT' : AnalyticAt ℂ T 0 := hk.comp (analyticAt_const.prod analyticAt_id)
  have hN : ∀ᶠ t in 𝓝 0, (B (y+t) * T t) i j ≠ 0 := by
    have hA' : AnalyticAt ℂ (fun t : ℂ => B (y+t)) 0 :=
      hcB.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero y)
    have hh : ContinuousAt (fun t => (B (y+t) * T t) i j) 0 :=
      (entry i j).continuous.continuousAt.comp (analytic_mul hA' hT').continuousAt
    exact hh.eventually_ne (by simpa only [add_zero] using hp)
  have hu' : ∀ᶠ t in 𝓝 (g 0), Fundamental A U t := by rw [show g 0 = x from h₀]; exact hU
  have ht : Tendsto (fun t : ℂ => y+t) (𝓝 0) (𝓝 y) := by
    simpa only [add_zero] using ((hasDerivAt_id' 0).const_add y).continuousAt.tendsto
  have hR : ∀ᶠ t in 𝓝 0, Respects a b (T t) := (slice_left hr).self_of_nhds
  have he : ∀ᶠ t in 𝓝 0, ∃ c : ℂ, D t * (M t - c • B (y+t)) * D t ∈ parabolicSpace b 1 ∧
      (d t = 1 → c ≠ 0) := by
    filter_upwards [frame_ode (T:=L 0) ha hu' hW,ha.continuousAt.eventually hu',ht.eventually hW,hN,
      hJ,hR.eventually_nhds,slice_right hr,(slice_left hf.eventually_analyticAt).self_of_nhds]
      with t hode u w hNZ hj hRg hr' hf'
    let J := frame W U (y+t) (g t) R
    let Y := frame U W (g t) (y+t) (deriv L 0)
    have hxj : T t * J = D t := (frame_comp (L 0) R u.1).trans (by rw [hE];rfl)
    have hyj : Y * J = M t := frame_comp (deriv L 0) R u.1
    have hdd : D t * D t = D t := (frame_comp E E w.1).trans (by rw [hEE];rfl)
    have hder : HasDerivAt (fun s => tracked U W L y f (s,t)) (Y - d t • (T t * A (g t))) 0 := by
      have hs : AnalyticAt ℂ (fun s => f (s,t)) 0 := hf'.comp_of_eq
        (show AnalyticAt ℂ (fun s : ℂ => (s,t)) 0 from analyticAt_id.prod analyticAt_const) rfl
      simpa only [zero_smul,zero_add,tracked,T,g,d,Y] using frame_derivative hs.differentiableAt.hasDerivAt
        (hasDerivAt_const 0 (y+t)) hL.differentiableAt.hasDerivAt u w
    exact transfer_tangent hij hRg.self_of_nhds hj hxj hdd hyj hNZ
      (respects_derivative hode hRg) (respects_derivative hder hr')
  have hd' : d 0 = 1 := (show (fun s => f (s,0)) =ᶠ[𝓝 0] (fun s => x+s) from h₁).deriv_eq.trans
    ((hasDerivAt_id' 0).const_add x).deriv
  refine ⟨S,?_,?_⟩
  · obtain ⟨c,hc,hc'⟩ := he.self_of_nhds
    simp only [M,D,add_zero] at hc
    have hh := supported_nonvertical hn hc (hc' hd')
    simpa only [frame,mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _
      (isUnit_iff_ne_zero.mpr hW.self_of_nhds.1)] using hh
  have hs : Tendsto (fun t : ℂ => t-y) (𝓝 y) (𝓝 0) := by
    simpa only [sub_self] using ((hasDerivAt_id' y).sub_const y).continuousAt.tendsto
  filter_upwards [hs.eventually he] with t h
  obtain ⟨c,hc,_⟩ := h
  exact ⟨c,by simpa only [M,D,add_sub_cancel] using hc⟩

end
end ZilberPink.CurveMatch
