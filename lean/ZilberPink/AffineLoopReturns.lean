import ZilberPink.AAGRestriction

/-!
# Loop classes returning every sheet of a covering
-/

namespace ZilberPink.PathCover

open Set Topology Function Path.Homotopic.Quotient
noncomputable section

variable {Ω X Y : Type} [TopologicalSpace Ω] [TopologicalSpace X] [TopologicalSpace Y]
    {π : Ω → X} (hπ : IsCoveringMap π) {x y : X}

def Returns (α : Path.Homotopic.Quotient x x) : Prop := ∀ u, hπ.monodromy α u = u

theorem returns_iff (γ : Path x x) :
    Returns hπ (mk γ) ↔ ∀ τ : unitInterval → Ω, Continuous τ → (∀ t, π (τ t) = γ t) → τ 1 = τ 0 := by
  constructor
  · intro h τ hc he
    let u : π ⁻¹' {x} := ⟨τ 0,(he 0).trans γ.source⟩
    have hr : hπ.liftPath γ u.val (γ.source.trans u.property.symm) 1 = u.val := congrArg Subtype.val (h u)
    have hh : (⟨τ,hc⟩ : C(unitInterval,Ω)) = hπ.liftPath γ u.val (γ.source.trans u.property.symm) :=
      (hπ.eq_liftPath_iff' _).mpr ⟨funext he,rfl⟩
    rwa [← hh] at hr
  intro h u
  let G := hπ.liftPath γ u.val (γ.source.trans u.property.symm)
  exact Subtype.ext ((h G G.continuous (congrFun (hπ.liftPath_lifts ..))).trans (hπ.liftPath_zero ..))

theorem returns_trans_iff {β : Path.Homotopic.Quotient x x} (hb : Returns hπ β)
    (α : Path.Homotopic.Quotient x x) : Returns hπ (α.trans β) ↔ Returns hπ α := by
  unfold Returns at hb ⊢
  simp only [hπ.monodromy_trans_apply,hb]

theorem returns_conjugate_iff (α : Path.Homotopic.Quotient x y) (β : Path.Homotopic.Quotient y y) :
    Returns hπ ((α.trans β).trans α.symm) ↔ Returns hπ β := by
  have hi (u) : hπ.monodromy α.symm (hπ.monodromy α u) = u := by
    rw [← hπ.monodromy_trans_apply,trans_symm,hπ.monodromy_refl]
    rfl
  constructor
  · intro h v
    obtain ⟨u,rfl⟩ := (hπ.monodromy_bijective α).2 v
    apply (hπ.monodromy_bijective α.symm).1
    rw [hi,← hπ.monodromy_trans_apply α,← hπ.monodromy_trans_apply]
    exact h u
  intro h v
  rw [hπ.monodromy_trans_apply,hπ.monodromy_trans_apply,h _,hi]

namespace Restriction

variable {i : Y → X} (hi : IsEmbedding i)

abbrev total (π : Ω → X) (i : Y → X) := ↥(π ⁻¹' range i)
def proj (u : total π i) : Y := hi.toHomeomorph.symm ⟨π u.val,u.property⟩

omit [TopologicalSpace Ω] in
theorem commutes (u : total π i) : i (proj hi u) = π u.val :=
  congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply _)

include hπ in
theorem covering : IsCoveringMap (proj (π := π) hi) :=
  (hπ.restrictPreimage (range i)).homeomorph_comp hi.toHomeomorph.symm

omit [TopologicalSpace Ω] in
theorem finite (hfin : ∀ x, (π ⁻¹' {x}).Finite) (y : Y) :
    (proj (π := π) hi ⁻¹' {y}).Finite := by
  refine ((hfin (i y)).preimage Subtype.val_injective.injOn).subset fun u hu => ?_
  exact (commutes hi u).symm.trans (congrArg i hu)

theorem returns {b : Y} (γ : Path b b) (h : Returns (covering hπ hi) (mk γ)) :
    Returns hπ (mk (γ.map hi.continuous)) := by
  apply (returns_iff hπ _).mpr
  intro τ hc he
  let F (t) : total π i := ⟨τ t,γ t,(he t).symm⟩
  have hh (t) : proj hi (F t) = γ t := hi.injective ((commutes hi (F t)).trans (he t))
  exact congrArg Subtype.val ((returns_iff _ _).mp h F (hc.subtype_mk _) hh)

end Restriction

end
end ZilberPink.PathCover
