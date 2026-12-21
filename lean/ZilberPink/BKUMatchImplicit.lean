import ZilberPink.BKUMatchFrame
import ZilberPink.BKUMatchUniform

/-!
# Deforming a match while preserving one forbidden entry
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

variable {L : ℂ → Retract.Rect n r}

def tracked (U : ℂ → Mat r) (W : ℂ → Mat n) (L : ℂ → Retract.Rect n r) (y : ℂ) (g : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :=
  frame U W (g p) (y+p.2) (L p.1)

/-- An arc of initial states moving the first projection but
fixing the second extends across the second coordinate. -/
theorem solve_entry (hu : AnalyticAt ℂ U x) (hw : AnalyticAt ℂ W y)
    (hU : Fundamental A U x) (hW : Fundamental B W y)
    (hl : AnalyticAt ℂ L 0)
    (hz : ∀ᶠ s in 𝓝 0, frame U W (x+s) y (L s) i j = 0)
    (hn : (frame U W x y (L 0) * A x) i j ≠ 0) :
    ∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g (0,0) ∧ g (0,0) = x ∧
      (∀ᶠ s in 𝓝 0, g (s,0) = x+s) ∧ (∀ᶠ p in 𝓝 (0,0), tracked U W L y g p i j = 0) ∧
      ∀ (u : ℂ → ℂ), ContinuousAt u 0 → u 0 = x →
        (∀ᶠ t in 𝓝 0, frame U W (u t) (y+t) (L 0) i j = 0) →
        u =ᶠ[𝓝 0] fun t => g (0,t) := by
  let F : ℂ × (ℂ × ℂ) → ℂ := fun p => frame U W p.1 (y+p.2.2) (L p.2.1) i j
  let p₀ : ℂ × (ℂ × ℂ) := (x,(0,0))
  have h₁ : AnalyticAt ℂ (fun p : ℂ × (ℂ × ℂ) => y+p.2.2) p₀ :=
    analyticAt_const.add (analyticAt_snd.comp analyticAt_snd)
  have h₂ : AnalyticAt ℂ (fun p : ℂ × (ℂ × ℂ) => L p.2.1) p₀ :=
    hl.comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl
  have hF : AnalyticAt ℂ F (x,(0,0)) :=
    ((entry i j).analyticAt _).comp (frame_analytic analyticAt_fst h₁ h₂ hu
      (by simpa only [p₀,add_zero] using hw) hU.1)
  have h₀ : F (x,(0,0)) = 0 := by simpa only [F,add_zero] using hz.self_of_nhds
  have hd : HasDerivAt (fun t => F (t,(0,0))) (-(frame U W x y (L 0) * A x) i j) x := by
    have h := frame_derivative (hasDerivAt_id' x) (hasDerivAt_const x y) (hasDerivAt_const x (L 0)) hU hW
    simpa only [F,add_zero,frame,zero_smul,one_smul,Matrix.mul_zero,Matrix.zero_mul,zero_sub,Matrix.neg_apply]
      using Retract.derivative_entry h i j
  obtain ⟨g,ha,he,hg⟩ := analytic_simple_root hF h₀ hd (neg_ne_zero.mpr hn)
  refine ⟨g,ha,he,?_,?_,?_⟩
  · have ht : Tendsto (fun s : ℂ => (x+s,(s,(0:ℂ)))) (𝓝 0) (𝓝 (x,(0,0))) := by
      simpa only [Pi.add_apply,add_zero,id_eq] using
        (((continuous_const (y:=x)).add continuous_id).prodMk (continuous_id.prodMk (continuous_const (y:=(0:ℂ))))).tendsto 0
    filter_upwards [hz,ht.eventually hg] with s hs h
    exact (h.mp (by simpa only [F,add_zero] using hs)).symm
  · have ht : Tendsto (fun p => (g p,p)) (𝓝 (0,0)) (𝓝 (x,(0,0))) := by
      rw [←he]
      exact (ha.continuousAt.prodMk continuousAt_id).tendsto
    exact (ht.eventually hg).mono fun p h => h.mpr rfl
  intro u hc he' hv
  have ht : Tendsto (fun t : ℂ => (u t,((0:ℂ),t))) (𝓝 0) (𝓝 (x,(0,0))) := by
    rw [←he']
    exact (hc.prodMk (continuousAt_const.prodMk continuousAt_id)).tendsto
  filter_upwards [ht.eventually hg,hv] with t h h'
  exact h.mp h'

end
end ZilberPink.CurveMatch
