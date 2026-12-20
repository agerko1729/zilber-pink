import ZilberPink.MeridianOrbitSlide

/-! A parameter loop acts by one slide of the pointed punctured plane. -/

namespace ZilberPink.MeridianOrbit

open Set Filter Function Arithmetic Trace Energy Energy.Characters
open scoped Topology
noncomputable section

variable {r : ℕ} {X Y Z : Plane}

variable {B : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q) (x : B)

private def realized (u : (D.sheets (D.X x).G).Total) : Prop :=
  ∃ e : Change (D.X u.proj) (D.X x), Slide e ∧ u.label = e.loops

private theorem realized_local (u : (D.sheets (D.X x).G).Total) :
    ∀ᶠ v in 𝓝 u, realized D x v = realized D x u := by
  let S := D.sheets (D.X x).G
  obtain ⟨y,g⟩ := u
  filter_upwards [S.eventually_point ⟨y,g⟩,
    S.continuous_proj.continuousAt.tendsto.eventually (nearby_slide D y)] with v hv hh
  obtain ⟨z,f⟩ := v
  obtain ⟨h,he⟩ := hv
  obtain ⟨e,hS,hL⟩ := hh h
  have ht : f = g ∘ e.loops.symm := by
    rw [hL]
    exact eq_of_heq (Sheets.Total.mk.inj he).2
  apply propext
  constructor
  · rintro ⟨a,ha,hf⟩
    refine ⟨e.trans a,hS.trans ha,?_⟩
    change f = a.loops at hf
    change g = (e.trans a).loops
    rw [Change.loops_trans]
    funext t
    change g t = a.loops (e.loops t)
    rw [←hf,ht,comp_apply,MulEquiv.symm_apply_apply]
  rintro ⟨a,ha,hg⟩
  refine ⟨e.symm.trans a,hS.symm.trans ha,?_⟩
  change g = a.loops at hg
  change f = (e.symm.trans a).loops
  rw [ht,hg,Change.loops_trans,Change.loops_symm]
  rfl

theorem realizes_action (g : FundamentalGroup B x) :
    ∃ e : Change (D.X x) (D.X x), Slide e ∧ D.action x g = e.loops := by
  let S := D.sheets (D.X x).G
  have hs : (D.action x g : (D.X x).G → (D.X x).G) ∈ S.reached ⟨x,id⟩ x := by
    rw [D.reached_action]
    exact ⟨g,rfl⟩
  obtain ⟨γ⟩ := hs
  have he : IsLocallyConstant (fun t => realized D x (γ t)) :=
    IsLocallyConstant.iff_eventually_eq _ |>.mpr fun t =>
      γ.continuous.continuousAt.tendsto.eventually (realized_local D x (γ t))
  have ht := he.apply_eq_of_preconnectedSpace 0 1
  rw [γ.source,γ.target] at ht
  have h₀ : realized D x ⟨x,id⟩ := ⟨Change.refl _,slide_refl _,by rw [Change.loops_refl];rfl⟩
  obtain ⟨e,h,hg⟩ := ht.mp h₀
  exact ⟨e,h,DFunLike.coe_injective hg⟩

end
end ZilberPink.MeridianOrbit
