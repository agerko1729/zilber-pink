import ZilberPink.RiemannModelLabels
import ZilberPink.RiemannModelGrowth

/-!
# Holomorphic functions with a polynomial bound on a finite planar cover
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Sheets
variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P}
    (S : Sheets π)

abbrev z (y : Ω) := (π y).val

structure Controlled (f : Ω → ℂ) : Prop where
  analytic : ∀ y, AnalyticAt ℂ (f ∘ (S.A.chart y).lift) (π y).val
  growth : Grows (z (π := π)) f

namespace Controlled
variable {S} {f : Ω → ℂ}

theorem germ (h : S.Controlled f) (x : Ω) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (π x).val ∧ f =ᶠ[𝓝 x] g ∘ z (π := π) := by
  let L := S.A.chart x
  refine ⟨f ∘ L.lift,h.analytic x,?_⟩
  filter_upwards [L.open_image.eventually_mem (S.A.mem x)] with y hy
  exact congrArg f (L.recover hy).symm

theorem continuous (h : S.Controlled f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨g,hg,he⟩ := h.germ x
  exact (hg.continuousAt.comp_of_eq S.A.cont.continuousAt rfl).congr_of_eventuallyEq he

theorem along (h : S.Controlled f) (t : punctured P) (i : S.I) :
    AnalyticAt ℂ (f ∘ S.branch t i) t.val := by
  have ha := h.analytic (S.list t i)
  rwa [S.list_proj] at ha

theorem listed (h : S.Controlled f) (i : S.I) :
    Grows Subtype.val (fun t => f (S.list t i)) := by
  obtain ⟨C,N,hC,h⟩ := h.growth
  refine ⟨C,N,hC,fun t => ?_⟩
  simpa only [z,S.list_proj] using h (S.list t i)

theorem polynomial {ι : Type} {v : Ω → ι → ℂ} (h : ∀ i, S.Controlled (fun x => v x i))
    (p : MvPolynomial ι ℂ) : S.Controlled (fun x => MvPolynomial.eval (v x) p) :=
  ⟨fun x => AnalyticAt.aeval_mvPolynomial (fun i => (h i).analytic x) p,
    Grows.polynomial (fun i => (h i).growth) p⟩

theorem mul {g : Ω → ℂ} (h : S.Controlled f) (k : S.Controlled g) :
    S.Controlled (fun x => f x * g x) :=
  ⟨fun x => (h.analytic x).mul (k.analytic x),h.growth.mul k.growth⟩

end Controlled

theorem controlled_z : S.Controlled (z (π := π)) := by
  refine ⟨fun y => ?_,Grows.coord _⟩
  let L := S.A.chart y
  have h : (π y).val ∈ L.domain := L.project (S.A.mem y)
  exact analyticAt_id.congr ((L.open_domain.eventually_mem h).mono fun u hu => (L.proj u hu).symm)

end Sheets

end
end ZilberPink.RiemannCover
