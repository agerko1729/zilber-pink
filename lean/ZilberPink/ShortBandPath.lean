import ZilberPink.LevelReturnDeck

/-!
# Prefixing an ordinary loop reads the corresponding kernel label
-/

namespace ZilberPink.RiemannCover.Model.Tower

open Set Function Trace PathCover
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {x : M.Ω}
    (L : Tower M x) {H : Type} [Group H] {ρ : M.fundamental x →* H} (h : L.Realizes ρ)

def initial : ↥(L.A.map ⁻¹' {x}) := ⟨L.u.val,congrArg Subtype.val L.atMark⟩

theorem monodromy_mark (a : FundamentalGroup M.Ω x) :
    (L.cover.monodromy a.toPath L.initial).val = (L.reach (eta _ a)).val.val := by
  change _ = (L.N.turn _ (completedMap _ (eta _ a)) L.u).val
  rw [completedMap_eta,L.N.turn_eta]
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at hγ
  subst a
  let p := γ.map M.S.cover.continuous
  let b := L.cover.liftPath γ L.u.val (γ.source.trans L.initial.property.symm)
  have h : b = L.N.S.cover.liftPath p L.u.val (p.source.trans L.u.property.symm) := by
    apply (L.N.S.cover.eq_liftPath_iff' _).mpr
    refine ⟨funext fun t => (L.A.proj _).symm.trans ?_,L.cover.liftPath_zero ..⟩
    exact congrArg M.π (congrFun (L.cover.liftPath_lifts γ L.u.val _) t)
  exact DFunLike.congr_fun h 1

theorem prefix_deck {y : M.Ω} (p : Path.Homotopic.Quotient x y) (a : FundamentalGroup M.Ω x) :
    (L.cover.monodromy (a.toPath.trans p) L.initial).val =
      (L.deck h (ρ.rangeRestrict (eta _ a))).map (L.cover.monodromy p L.initial).val := by
  let g := ρ.rangeRestrict (eta _ a)
  have he : (L.cover.monodromy a.toPath L.initial).val = (L.deck h g).map L.initial.val := by
    rw [L.monodromy_mark,← L.mark_reach h,← L.at_deck h]
    rfl
  have hn := monodromy_natural L.cover L.cover (L.deck h g).continuous (L.deck_proj h g) p L.initial
  rw [L.cover.monodromy_trans_apply]
  exact (congrArg (fun z => (L.cover.monodromy p z).val) (Subtype.ext he)).trans hn.symm

theorem path_to (z : L.N.Ω) : ∃ p : Path.Homotopic.Quotient x (L.A.map z),
    (L.cover.monodromy p L.initial).val = z := by
  let γ := (PathConnectedSpace.joined L.u.val z).somePath
  let p := (γ.map L.cover.continuous).cast L.initial.property.symm rfl
  have h : γ.toContinuousMap = L.cover.liftPath p L.u.val (p.source.trans L.initial.property.symm) :=
    (L.cover.eq_liftPath_iff' _).mpr ⟨rfl,γ.source⟩
  exact ⟨Path.Homotopic.Quotient.mk p,(DFunLike.congr_fun h.symm 1).trans γ.target⟩

end
end ZilberPink.RiemannCover.Model.Tower
