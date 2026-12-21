import ZilberPink.BKUMatchInitial

/-!
# A family of filtered analytic changes from an arc of initial states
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

include ha hb hc hx hy hu hw hU hW in
/-- All filtration equations hold on a common neighborhood.
The implicit function supplies one equation. Algebraic tests
on its Taylor coefficients supply the others. -/
theorem deform (hl : AnalyticAt ℂ L 0) (hn : (frame U W x y (L 0) * A x) i j ≠ 0)
    (hs : ∀ᶠ s in 𝓝 0, state (x+s) y (frame U W (x+s) y (L s)) ∈
      MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (states P Q A B a b i j))) :
    ∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g (0,0) ∧ g (0,0) = x ∧ (∀ᶠ s in 𝓝 0, g (s,0) = x+s) ∧
      AnalyticAt ℂ (tracked U W L y g) (0,0) ∧ (∀ᶠ p in 𝓝 (0,0), Respects a b (tracked U W L y g p)) ∧
      ∀ (u : ℂ → ℂ), ContinuousAt u 0 → u 0 = x →
        (∀ᶠ t in 𝓝 0, frame U W (u t) (y+t) (L 0) i j = 0) →
        u =ᶠ[𝓝 0] fun t => g (0,t) := by
  have hz : ∀ᶠ s in 𝓝 0, frame U W (x+s) y (L s) i j = 0 := hs.mono fun s ht => initial_zero ht
  obtain ⟨g,hg,h₀,he,ht,hun⟩ := solve_entry hu hw hU.self_of_nhds hW.self_of_nhds hl hz hn
  let T := tracked U W L y g
  have hT : AnalyticAt ℂ T (0,0) :=
    frame_analytic hg (analyticAt_const.add analyticAt_snd) (hl.comp_of_eq analyticAt_fst rfl)
      (h₀.symm ▸ hu) (by simpa using hw) (h₀.symm ▸ hU.self_of_nhds.1)
  have hg' : Tendsto g (𝓝 (0,0)) (𝓝 x) := h₀ ▸ hg.continuousAt.tendsto
  have hp : ∀ᶠ q in 𝓝 (0,0), (T q * A (g q)) i j ≠ 0 := by
    have hk : ContinuousAt (fun q => (T q * A (g q)) i j) (0,0) :=
      (((entry i j).analyticAt _).comp (analytic_mul hT ((hc x hx).comp_of_eq hg h₀))).continuousAt
    apply hk.eventually_ne
    simpa only [T,tracked,h₀,add_zero] using hn
  have hseg : ∀ᶠ s in 𝓝 0, ∀ᶠ t in 𝓝 0, Respects a b (T (s,t)) := by
    have hv := (hg'.eventually hU.eventually_nhds).and
      (hg'.eventually (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx))
    filter_upwards [slice_left ((hg.eventually_analyticAt.and hT.eventually_analyticAt).and (hv.and hp)),
        slice_left ht,he,hs] with s h₁ h₂ h₃ h₄
    obtain ⟨⟨hk,hk'⟩,⟨hU',hx'⟩,hp'⟩ := h₁.self_of_nhds
    have hg₁ : AnalyticAt ℂ (fun t => g (s,t)) 0 := hk.comp (analyticAt_const.prod analyticAt_id)
    let H : Segment P Q A B i j := ⟨y,_,fun t => T (s,t),hg₁,hk'.comp (analyticAt_const.prod analyticAt_id),
      hx',hy,hp',h₂,frame_ode (T:=L s) hg₁ hU' hW⟩
    exact respects_of_limit ha hb hc H (by simpa only [H,Segment.run,T,tracked,h₃,add_zero] using h₄)
  refine ⟨g,hg,h₀,he,hT,?_,hun⟩
  refine eventually_all.mpr fun k => eventually_all.mpr fun l => ?_
  by_cases h : b k < a l
  · have hh := uniform_zero (((entry k l).analyticAt _).comp hT)
      (hseg.mono fun _ h' => h'.mono fun _ h'' => h'' k l h)
    exact hh.mono fun _ h' _ => h'
  exact .of_forall fun _ ht => (h ht).elim

end
end ZilberPink.CurveMatch
