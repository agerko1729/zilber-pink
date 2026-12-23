import ZilberPink.BKUFieldReal
import ZilberPink.GaugeGenericTuple
import ZilberPink.BKUFieldParallel

/-!
# First-order reality is equivalent to local constancy under conjugation
-/

/-!
## Returning from a relation chart to all coherent nearby conjugates
-/

namespace ZilberPink.Coordinates.FieldTransport

open Function Set Filter
open scoped Topology
noncomputable section

open Specialization Matrix
variable {m n d r : ℕ}

variable {w : Vec n} {A : Vec d → Mat r} {u : Vec r} {C : Chart w d}
    {p : Vec m → Vec d}

theorem parallel_of_chart (F : Chart (origin w A u) m)
    (hp : AnalyticAt ℂ p 0) (h₀ : p 0 = 0)
    (he : C.g ∘ p =ᶠ[𝓝 0] fun t => F.g t ∘ Fin.castAdd r)
    (h : flat F p =ᶠ[𝓝 0] fun _ => u) : Parallel C A u := by
  let o := origin w A u
  let g := fun z : Vec d × Vec (n+r) => z.2 ∘ F.idx - o ∘ F.idx
  have hg : Tendsto g (𝓝 (0,o)) (𝓝 0) := by
    have hc : Continuous g := (continuous_pi fun j => (continuous_apply (F.idx j)).comp continuous_snd).sub continuous_const
    simpa only [g,sub_self] using hc.tendsto (0,o)
  have hp' : Tendsto p (𝓝 0) (𝓝 0) := by simpa only [h₀] using hp.continuousAt.tendsto
  have hl : Tendsto Prod.fst (𝓝 ((0:Vec d),o)) (𝓝 0) := continuous_fst.tendsto _
  have hr : Tendsto Prod.snd (𝓝 ((0:Vec d),o)) (𝓝 o) := continuous_snd.tendsto _
  filter_upwards [hg.eventually he,hg.eventually h,hl.eventually C.coords,
    hg.eventually (hp'.eventually C.coords),hr.eventually F.recover] with z he hh h₁ h₂ hF hz
  obtain ⟨hc,σ,hσ⟩ := hz
  have hh' : F.g (g z) = z.2 := by
    apply hF
    rw [hσ]
    intro q hq
    exact (GaugeDescent.value_act o q σ).trans ((congrArg σ hq).trans (map_zero σ))
  have ht : p (g z) = z.1 := by
    have hu : C.g (p (g z)) = C.g z.1 := by simpa only [Function.comp_apply,hh',hc] using he
    rw [hu,h₁] at h₂
    exact (add_left_cancel h₂).symm
  simpa only [flat,inverseColumn,Function.comp_apply,tailColumn,ht,hh',back] using hh

end
end ZilberPink.Coordinates.FieldTransport

/-! ## The first-order criterion -/

namespace ZilberPink.Coordinates.FieldTransport

open Function Set Filter
open scoped Topology
noncomputable section

open Specialization Matrix
variable {m n d r : ℕ}

variable {w : Vec n} {A S : Vec d → Mat r} {C : Chart w d} {u : Vec r}

/-- This concerns the simultaneous arithmetic orbit of the base
and one de Rham column. The acted-on tuple is restricted to a
neighborhood of the initial tuple. -/
theorem firstOrderReal_iff_parallel (D : BaseDeRham C.g A S)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hi : (A 0).det ≠ 0) (hu : star u = u) :
    FirstOrderReal C A u ↔ Parallel C A u := by
  refine ⟨fun h => ?_,fun h => h.firstOrderReal hu⟩
  obtain ⟨_,F,hF⟩ := exists_regular_chart (origin w A u)
  obtain ⟨p,hp,h₀,he,_⟩ := F.exists_append_projection C
  exact parallel_of_chart F hp h₀ he
    (flat_eq_const F hF D ha hi hp h₀ he (h.zero_speed ha hi hu F hp h₀ he))

end
end ZilberPink.Coordinates.FieldTransport
