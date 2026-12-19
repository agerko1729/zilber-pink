import ZilberPink.OGProjection
import ZilberPink.OGDirections
import ZilberPink.OGTest

/-!
# Membership as an analytic germ from all directional jets
-/

namespace ZilberPink.OrbitDescent.Jet

open Filter Matrix
open scoped Topology

abbrev LocalFrame (d r h : ℕ) := Vec d → Matrix (Fin r) (Fin h) ℂ

variable {d r h : ℕ} {B : LocalFrame d r h} {f : Vec d → Vec r}

theorem section_iff_jets
    (hb : ∀ i j, AnalyticAt ℂ (fun x => B x i j) 0) (hi : LinearIndependent ℂ (B 0).col)
    (hf : ∀ i, AnalyticAt ℂ (fun x => f x i) 0) :
    (∀ᶠ x in 𝓝 0, f x ∈ (B x).mulVecLin.range) ↔
      ∀ v : Vec d, (∀ i, IsAlgebraic ℚ (v i)) → ∀ l,
        truncate l (fun z => f (z • v)) ∈ jetSpace l (fun z => B (z • v)) := by
  have ha (v : Vec d) : AnalyticAt ℂ (fun z : ℂ => f (z • v)) 0 :=
    analyticAt_pi_iff.mpr fun i => along_analytic (hf i) v
  constructor
  · exact fun h v _ _ => ⟨_, ha v, (along_tendsto v).eventually h, rfl⟩
  intro hj
  obtain ⟨D, hd, hk⟩ := analytic_projection hb hi
  have he (i : Fin r) : ∀ᶠ x in 𝓝 0, D x i ⬝ᵥ f x = 0 := by
    have hu : AnalyticAt ℂ (fun x => D x i ⬝ᵥ f x) 0 :=
      Finset.analyticAt_fun_sum _ fun j _ => (hd i j).mul (hf j)
    refine germ_of_directions hu fun v hv => ?_
    have hvd : AnalyticAt ℂ (fun z : ℂ => D (z • v) i) 0 :=
      analyticAt_pi_iff.mpr fun j => along_analytic (hd i j) v
    refine jet_annihilator hvd (ha v) ?_ (hj v hv)
    filter_upwards [(along_tendsto v).eventually hk] with z hz
    intro w hw
    have hker : w ∈ (D (z • v)).mulVecLin.ker := hz.symm ▸ hw
    exact congrFun (LinearMap.mem_ker.mp hker) i
  filter_upwards [hk, eventually_all.mpr he] with x hx he
  rw [← hx, LinearMap.mem_ker]
  exact funext he

end ZilberPink.OrbitDescent.Jet
