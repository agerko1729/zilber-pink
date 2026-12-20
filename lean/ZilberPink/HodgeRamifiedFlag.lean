import ZilberPink.HodgeRamifiedLine
import ZilberPink.ACHFlag

/-!
# Descending a filtration when its frame on the covering disk degenerates
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace HodgeMinors

open ComplexGerms
open scoped Matrix.Norms.Elementwise

variable {r m : ℕ} {a : Fin r → ℤ} {F B : ℂ → Mat r}

/-- Only invertibility off the origin is required of the frame upstairs.
The frame downstairs is invertible at the origin. -/
theorem flag_of_power (hm : 0 < m) (hf : AnalyticAt ℂ F 0)
    (he : ∀ᶠ t in 𝓝[≠] (0:ℂ), (F t).det ≠ 0 ∧ (B (t^m)).det ≠ 0 ∧
      ∀ p, step a (F t) p = step a (B (t^m)) p) :
    ∃ G : ℂ → Mat r, AnalyticAt ℂ G 0 ∧ (G 0).det ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), (G z).det ≠ 0 ∧ ∀ p, step a (G z) p = step a (B z) p := by
  apply flag_extension_of_sections (eventually_of_power hm (he.mono fun _ ht => ht.2.1))
  intro p
  obtain ⟨k,e,h⟩ := exists_select a p
  obtain ⟨g,hg,h₀,hh⟩ := normalize_vanishing (analytic_wedge e hf) (he.mono fun _ ht => h.wedge_ne ht.1)
  have hr : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∃ c : ℂ, c ≠ 0 ∧ g t = c • wedge e (B (t^m)) := by
    filter_upwards [he,hh] with t ht hv
    obtain ⟨c,hc,he⟩ := hv
    obtain ⟨d,hd,hh⟩ := h.proportional ht.2.1 ht.1 (ht.2.2 p).subset
    exact ⟨c*d,mul_ne_zero hc hd,by rw [he,hh,smul_smul]⟩
  obtain ⟨b,hb,hb₀,ht⟩ := line_of_power (f := fun t => wedge e (B t)) hm hg h₀ hr
  obtain ⟨s,hs,hi⟩ := h.exists_sections hb hb₀ ht
  exact ⟨k,e,s,h,hs,hi⟩

end HodgeMinors
end
end ZilberPink.Coordinates
