import ZilberPink.WeierstrassPreparation
import ZilberPink.WeierstrassRoots

/-!
# Reduction to polynomials on a vertical slice

A single holomorphic equation, nontrivial along the central
vertical line, gives a monic polynomial. Every holomorphic
function on the original germ agrees with a polynomial of
lower degree at all nearby roots.
-/

namespace ZilberPink.Coordinates.Weierstrass

open Filter Set
open scoped Topology

variable {d m : ℕ} {x : Vec d} {w : ℂ} {f : Vec d × ℂ → ℂ}

theorem prepare_at (hf : AnalyticAt ℂ f (x, w))
    (hn : analyticOrderAt (fun z : ℂ => f (x, w + z)) 0 ≠ ⊤) :
    ∃ (m : ℕ) (c : Vec d → Vec m), AnalyticAt ℂ c x ∧ c x = 0 ∧
      ∀ᶠ u in 𝓝 (x, w), (f u = 0 ↔ monic (c u.1) (u.2 - w) = 0) := by
  let F := fun u => f ((x, w) + u)
  have ha : AnalyticAt ℂ F 0 := hf.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hn
  have ho : analyticOrderAt (fun z : ℂ => F (0, z)) 0 = (m : ℕ∞) := by
    simpa [F] using hm.symm
  obtain ⟨c, g, hc, hc₀, hg, hg₀, he⟩ := preparation ha ho
  refine ⟨m, fun y => c (y - x), hc.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self _),
    by simp [hc₀], ?_⟩
  have ht : Tendsto (fun u => u - (x, w)) (𝓝 (x, w)) (𝓝 0) := by
    have h : ContinuousAt (fun u : Vec d × ℂ => u - (x, w)) (x, w) := by fun_prop
    simpa only [sub_self] using h.tendsto
  filter_upwards [ht.eventually he, ht.eventually (hg.continuousAt.eventually_ne hg₀)] with u hu hn
  rw [show F (u - (x, w)) = f u by simp [F]] at hu
  rw [hu, mul_eq_zero, or_iff_left hn]
  rfl

theorem remainder_at {c : Vec d → Vec m} (hc : AnalyticAt ℂ c x) (h₀ : c x = 0)
    (hf : AnalyticAt ℂ f (x, w)) :
    ∃ r : Vec d → Vec m, AnalyticAt ℂ r x ∧
      ∀ᶠ y in 𝓝 x, ∀ z, monic (c y) z = 0 → f (y, w + z) = lower (r y) z := by
  let F := fun u => f ((x, w) + u)
  have ha : AnalyticAt ℂ F 0 := hf.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)
  obtain ⟨R, U, hR, _, he⟩ := division (m := m) ha
  let C := fun y => (y - x, c y)
  have hC : AnalyticAt ℂ C x := (analyticAt_id.sub analyticAt_const).prod hc
  have hz : C x = 0 := by simp [C, h₀]
  refine ⟨R ∘ C, hR.comp_of_eq hC hz, ?_⟩
  have ht : Tendsto (fun u : Vec d × ℂ => (C u.1, u.2)) (𝓝 (x, 0)) (𝓝 0) := by
    have h : ContinuousAt (fun u : Vec d × ℂ => (C u.1, u.2)) (x, 0) :=
      (hC.continuousAt.comp_of_eq continuousAt_fst rfl).prodMk continuousAt_snd
    simpa only [hz, Prod.mk_zero_zero] using h.tendsto
  filter_upwards [eventually_all_roots hc h₀ (ht.eventually he)] with y hy z hz
  have hh := hy z hz
  change f (x + (y - x), w + z) = lower (R (C y)) z + monic (c y) z * U (C y, z) at hh
  simpa only [add_sub_cancel, hz, zero_mul, add_zero, Function.comp_apply] using hh

end ZilberPink.Coordinates.Weierstrass
