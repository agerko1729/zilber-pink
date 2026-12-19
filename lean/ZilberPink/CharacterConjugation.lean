import ZilberPink.CharacterTracking
import ZilberPink.SplitConjugation
import ZilberPink.CharacterStabilizerPull

/-!
# Character monodromy is inverse substitution by section conjugation
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Family
open unitInterval
variable {B A : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q) (x : B)

theorem splitExact : Trace.SplitExact (D.vertical x) (D.projLoops x) (D.sectionLoops x) :=
  ⟨D.injective_vertical x,D.exact_tube x,fun g => DFunLike.congr_fun (D.splits x) g⟩

/-- The action of the parameter group on the vertical group by conjugation,
using the splitting defined by the marked point. -/
def action : FundamentalGroup B x →* MulAut (D.X x).G :=
  (D.splitExact x).conjugation.comp (D.sectionLoops x)

variable {x} {χ χ' : (D.X x).G → A}

theorem endpoint_label (γ : Path (⟨x,χ⟩ : (D.sheets A).Total) ⟨x,χ'⟩) :
    χ' = transfer (D.action x (.fromPath (.mk (γ.map (D.sheets A).continuous_proj)))) χ := by
  let g : FundamentalGroup B x := .fromPath (.mk (γ.map (D.sheets A).continuous_proj))
  let e := D.action x g
  funext v
  obtain ⟨b,hb,he⟩ := D.tracks_conjugation γ (e.symm v)
  have hh : b = e (e.symm v) := D.injective_vertical x
    (he.trans ((D.splitExact x).conjugation_val (D.sectionLoops x g) (e.symm v)).symm)
  rwa [hh,e.apply_symm_apply] at hb

theorem lift_endpoint (χ : (D.X x).G → A) (γ : Path x x) :
    (D.sheets A).covering.liftPath γ.toContinuousMap ⟨x,χ⟩ γ.source 1 =
      ⟨x,transfer (D.action x (.fromPath (.mk γ))) χ⟩ := by
  let H := (D.sheets A).covering
  let F := H.liftPath γ.toContinuousMap ⟨x,χ⟩ γ.source
  have he (t) : (F t).proj = γ t := congrFun (H.liftPath_lifts γ.toContinuousMap ⟨x,χ⟩ γ.source) t
  have hd : ∃ χ', F 1 = ⟨x,χ'⟩ := by
    have hv := (he 1).trans γ.target
    generalize F 1 = u at hv ⊢
    obtain ⟨y,k⟩ := u
    change y = x at hv
    subst y
    exact ⟨k,rfl⟩
  obtain ⟨χ',hχ'⟩ := hd
  let δ : Path (⟨x,χ⟩ : (D.sheets A).Total) ⟨x,χ'⟩ := ⟨F,H.liftPath_zero ..,hχ'⟩
  have hp : δ.map (D.sheets A).continuous_proj = γ := by ext t; exact he t
  have ht := D.endpoint_label δ
  rw [hp] at ht
  exact hχ'.trans (congrArg (Sheets.Total.mk x) ht)

end Family

end
end ZilberPink.Energy.Characters
