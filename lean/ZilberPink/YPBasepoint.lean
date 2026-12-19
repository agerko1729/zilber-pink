import ZilberPink.YPUniversal

/-!
# Changing the starting point of the path cover

Following a fixed path backwards reindexes the based
classes and conjugates the deck action by the usual
change of base point on fundamental groups.
-/

namespace ZilberPink.PathCover

open Path.Homotopic.Quotient

variable {X : Type*} [TopologicalSpace X] {x y : X}

theorem existsUnique_deck (h : HasBasis X) {f : Total x → Total x}
    (hc : Continuous f) (hp : ∀ p, (f p).proj = p.proj) :
    ∃! a : FundamentalGroup X x, f = deck a := by
  obtain ⟨a,ha⟩ := deck_transitive (point x) (f (point x)) (hp _).symm
  refine ⟨a,(isCoveringMap h x).eq_of_comp_eq hc (continuous_deck a) (funext hp) _ ha.symm,?_⟩
  exact fun b hb => deck_injective (point x) ((congrFun hb _).symm.trans ha.symm)

noncomputable def prepend (γ : Path.Homotopic.Quotient x y) (p : Total y) : Total x :=
  ⟨p.proj,γ.trans p.path⟩

theorem continuous_prepend (γ : Path.Homotopic.Quotient x y) : Continuous (prepend γ) := by
  refine continuous_def.mpr fun S hS p hp => ?_
  obtain ⟨U,ho,hu,hh⟩ := hS (prepend γ p) hp
  refine ⟨U,ho,hu,fun z δ hδ => ?_⟩
  change prepend γ (extend p δ) ∈ S
  have he : prepend γ (extend p δ) = extend (prepend γ p) δ :=
    congrArg (Total.mk z) (trans_assoc γ p.path (mk δ)).symm
  rw [he]
  exact hh z δ hδ

noncomputable def rebase (γ : Path x y) : Total x ≃ₜ Total y where
  toFun := prepend (mk γ).symm
  invFun := prepend (mk γ)
  left_inv p := by
    change Total.mk _ ((mk γ).trans ((mk γ).symm.trans p.path)) = p
    rw [← trans_assoc,trans_symm,refl_trans]
  right_inv p := by
    change Total.mk _ ((mk γ).symm.trans ((mk γ).trans p.path)) = p
    rw [← trans_assoc,symm_trans,refl_trans]
  continuous_toFun := continuous_prepend _
  continuous_invFun := continuous_prepend _

theorem rebase_deck (γ : Path x y) (a : FundamentalGroup X x) (p : Total x) :
    rebase γ (deck a p) = deck (FundamentalGroup.fundamentalGroupMulEquivOfPath γ a) (rebase γ p) := by
  change Total.mk _ ((mk γ).symm.trans (a.toPath.trans p.path)) =
    Total.mk _ (((mk γ).symm.trans (a.toPath.trans (mk γ))).trans ((mk γ).symm.trans p.path))
  rw [trans_assoc,trans_assoc,← trans_assoc (mk γ),trans_symm,refl_trans]

end ZilberPink.PathCover
