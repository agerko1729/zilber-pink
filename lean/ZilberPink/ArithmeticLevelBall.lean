import ZilberPink.InfinitesimalSeparation

/-!
# One analytic slice continues all polynomial relations to the center
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}


variable {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n}
    {g : Vec n → Space d l} {u : Vec n → Fin l → ℂ} {x : ℂ}
local notation "k₀" => algebraicClosure ℚ ℂ

open ConstantRank
variable {q k : ℕ} {f : Vec n → Vec q}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {M : Vec n → Y}

/-- The same neighborhood works for every polynomial. Pull a
relation at a nearby point back to a ball on a single slice, then
use the identity theorem to continue it to the center. -/
theorem ArithmeticLeaves.continue_zero (H : ArithmeticLeaves C M) (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ t in 𝓝 0, M t = M 0 → ∀ p : MvPolynomial (Fin q) ℂ,
      (∀ᶠ y in 𝓝 t, M y = M t → p.eval (f y) = 0) → p.eval (f 0) = 0 := by
  obtain ⟨k,s,L,_,hh⟩ := (H h C.g (chart_coordinate C)).1
  obtain ⟨b,hb,hb₀,hm,he⟩ := hh.self_of_nhds.2.2.2
  let w := select s ∘ C.g
  have hw : ContinuousAt w 0 := (select s).continuous.continuousAt.comp C.analytic.continuousAt
  have hu : Tendsto b (𝓝 (w 0)) (𝓝 0) := by simpa only [hb₀,w,Function.comp_apply] using hb.continuousAt.tendsto
  have hg : AnalyticAt ℂ (f ∘ b) (w 0) := hf.comp_of_eq hb hb₀
  obtain ⟨R,hR,hg⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  filter_upwards [he,C.coords,(hu.comp hw.tendsto).eventually C.coords,
    hw.eventually (eventually_eventually_nhds.mpr hm),hw.eventually hb.eventually_analyticAt,
    hw.eventually (Metric.ball_mem_nhds _ hR)] with t he h₁ h₂ hm hb ht hmt p hp
  have hi : b (w t) = t := by
    have h' : C.g (b (w t)) = C.g t := he hmt
    change C.g (b (w t)) ∘ C.idx = _ at h₂
    rw [h',h₁] at h₂
    exact (add_left_cancel h₂).symm
  have ha : AnalyticOnNhd ℂ (fun z => p.eval (f (b z))) (Metric.ball (w 0) R) :=
    fun z hz => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (hg hz)) p
  have hu' : Tendsto b (𝓝 (w t)) (𝓝 t) := by simpa only [hi] using hb.continuousAt.tendsto
  have hz : ∀ᶠ z in 𝓝 (w t), p.eval (f (b z)) = 0 := by
    filter_upwards [hm,hu'.eventually hp] with z he hp
    exact hp (he.1.trans hmt.symm)
  have he' : p.eval (f (b (w 0))) = 0 :=
    ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected ht hz (Metric.mem_ball_self hR)
  exact hb₀ ▸ he'

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
