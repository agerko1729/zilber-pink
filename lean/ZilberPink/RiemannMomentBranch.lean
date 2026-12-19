import ZilberPink.RiemannMomentAnalytic

/-!
# The fiber through any valid solution is an analytic graph near that solution
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Moments
open Coordinates
variable {n d m : ℕ}

abbrev Data (n m : ℕ) := Param n m × ℂ
def Valid (d : ℕ) (u : Data n m) : Prop := ∃ v : Rows d n ℂ, Presents u.1 u.2 v

variable {u : Data n m} {x : Vec n}

theorem Valid.scalar (h : Valid d u) (hx : Satisfies u.1 u.2 x) :
    ∃ (k : Fin n) (g : Data n m → ℂ), value u.1 (k,some none) u.2 (x k) ≠ 0 ∧
      AnalyticAt ℂ g u ∧ g u = x k ∧ ∀ᶠ p in 𝓝 (x k,u),
        value p.2.1 (k,none) p.2.2 p.1 = 0 ↔ p.1 = g p.2 := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨i,rfl⟩ := (hv.satisfies_iff _).mp hx
  obtain ⟨k,hk⟩ := hv.1
  let f := fun p : ℂ × Data n m => value p.2.1 (k,none) p.2.2 p.1
  have hf : AnalyticAt ℂ f (v i k,u) :=
    analytic_value (analyticAt_fst.comp analyticAt_snd) (analyticAt_snd.comp analyticAt_snd) analyticAt_fst _
  obtain ⟨g,hg⟩ := analytic_simple_root hf (hx k).1 (hv.deriv k i) (hv.simple hk i)
  exact ⟨k,g,hv.simple hk i,hg⟩

theorem Valid.branch (h : Valid d u) (hx : Satisfies u.1 u.2 x) :
    ∃ G : Data n m → Vec n, AnalyticAt ℂ G u ∧ G u = x ∧
      ∀ᶠ p in 𝓝 (u,x), Valid d p.1 → (Satisfies p.1.1 p.1.2 p.2 ↔ p.2 = G p.1) := by
  obtain ⟨k,g,hn,ha,he,hs⟩ := h.scalar hx
  let G := fun y : Data n m => recover y.1 y.2 k (g y)
  have hh : value u.1 (k,some none) u.2 (g u) ≠ 0 := he.symm ▸ hn
  have hz : G u = x := by
    dsimp only [G]
    rw [he]
    exact (hx.eq_recover hn).symm
  refine ⟨G,analytic_recover analyticAt_fst analyticAt_snd ha k hh,hz,?_⟩
  have hden := (analytic_value analyticAt_fst analyticAt_snd ha (k,some none)).continuousAt.eventually_ne hh
  have h₁ : Tendsto (fun p : Data n m × Vec n => (p.2 k,p.1)) (𝓝 (u,x)) (𝓝 (x k,u)) :=
    (((continuous_apply k).comp continuous_snd).prodMk continuous_fst).tendsto _
  have h₂ : Tendsto (fun p : Data n m × Vec n => (g p.1,p.1)) (𝓝 (u,x)) (𝓝 (x k,u)) := by
    rw [← he]
    exact (ha.continuousAt.prodMk continuousAt_id).tendsto.comp continuousAt_fst.tendsto
  filter_upwards [h₁.eventually hs,h₂.eventually hs,continuousAt_fst.eventually hden] with p h₁ h₂ hn hp
  obtain ⟨v,hv⟩ := hp
  constructor
  · intro h
    have he : p.2 k = g p.1 := h₁.mp (h k).1
    exact (h.eq_recover (he.symm ▸ hn)).trans (congrArg (recover p.1.1 p.1.2 k) he)
  intro he
  rw [he]
  exact (hv.recover_root (h₂.mpr rfl) hn).1

end Moments

end
end ZilberPink.RiemannCover
