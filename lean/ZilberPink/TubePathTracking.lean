import ZilberPink.CharacterMovingLoop
import ZilberPink.CharacterLoopFamily
import ZilberPink.TubePathSquare

/-!
# Vertical loops transported along an arbitrary path between sheets
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open unitInterval
namespace Family
variable {B A : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q)
    {x y : B} {χ : (D.X x).G → A} {χ' : (D.X y).G → A}

theorem tracks_edge
    (γ : Path (⟨x,χ⟩ : (D.sheets A).Total) ⟨y,χ'⟩) (a : (D.X x).G) :
    let g := Path.Homotopic.Quotient.mk ((γ.map (D.sheets A).continuous_proj).map D.mark.continuous)
    ∃ b : (D.X y).G, χ' b = χ a ∧ (D.vertical x a).toPath.trans g = g.trans (D.vertical y b).toPath := by
  intro g
  let δ : Path x y := γ.map (D.sheets A).continuous_proj
  obtain ⟨α,hα⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  change FundamentalGroup.fromPath (.mk α) = a at hα
  subst a
  obtain ⟨v,hv,h₀⟩ := D.along_path δ α
  let β := D.rebase δ.target (v 1)
  have h₁ (t) : (v 1 t).val = (β t).val := (D.rebase_val δ.target (v 1) t).symm
  refine ⟨.fromPath (.mk β),?_,?_⟩
  · have h := (D.trace_continuation γ.toContinuousMap v hv).apply_eq_of_preconnectedSpace 1 0
    have hL := D.same_evaluation γ.source h₀
    have hR := D.same_evaluation γ.target h₁
    exact hR.symm.trans (h.trans hL)
  let F : C(I × I,D.Tube) :=
    ⟨fun p => ⟨(δ p.1,(v p.1 p.2).val),(v p.1 p.2).2⟩,
      ((δ.continuous.comp continuous_fst).prodMk hv).subtype_mk _⟩
  let edge₀ := α.map (D.inclusion x).continuous
  let edge₁ := β.map (D.inclusion y).continuous
  let κ := δ.map D.mark.continuous
  have hL (t) : F (0,t) = edge₀ t := Subtype.ext (Prod.ext δ.source (h₀ t))
  have hR (t) : F (1,t) = edge₁ t := Subtype.ext (Prod.ext δ.target (h₁ t))
  have ha (t) : F (t,0) = κ t := Subtype.ext (Prod.ext rfl (congrArg Subtype.val (v t).source))
  have hb (t) : F (t,1) = κ t := Subtype.ext (Prod.ext rfl (congrArg Subtype.val (v t).target))
  exact commute_edges F hL hR ha hb

end Family

end
end ZilberPink.Energy.Characters
