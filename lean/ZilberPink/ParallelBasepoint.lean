import ZilberPink.RegionDepthRestriction

/-!
# Reading ambient monodromy at an arbitrary reference point
-/

namespace ZilberPink.Coordinates.ProjectiveModel.SurjectiveCurve

open Set Function Module Filter Trace Variation.BandLevel DyadicOrbit.MatrixRows
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (C : M.SurjectiveCurve) (x : C.C.X) {y : X} (γ : Path (M.point (C.f x)) (M.point y)) {V : Variation M r} {hs : M.Smooth} {d m : ℕ}
    {S : (action (V.dyadicMatrices hs y) d).Translates} (L : V.BandLevel hs y S m)

def changedLoops : C.C.M.Loops x →* M.Loops y :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom.comp (C.regular.loops x)

omit [IrreducibleSpace X] in
theorem changedLoops_onto : Surjective (C.changedLoops x γ) :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).surjective.comp (C.loops_at (C.C.M.point x))

def changedBand : C.C.M.LoopCompletion x →* L.H := L.ρ.comp (completedMap (C.changedLoops x γ))

theorem changedBand_continuous : Continuous (C.changedBand x γ L) :=
  L.continuous.comp (completedMap_continuous _)

theorem changedBand_range : (C.changedBand x γ L).range = L.ρ.range := by
  have hs := completedMap_surjective _ (C.changedLoops_onto x γ)
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩
    exact ⟨_,rfl⟩
  rintro _ ⟨v,rfl⟩
  obtain ⟨w,rfl⟩ := hs v
  exact ⟨w,rfl⟩

theorem changedBand_eta (a : C.C.M.Loops x) : C.changedBand x γ L (eta _ a) = (L.label (C.changedLoops x γ a)).val :=
  congrArg L.ρ (completedMap_eta _ a)

variable {hG : C.proj.Arithmetic} {hx : C.C.M.AlgebraicPoint x} (K : hG.KernelAt hx (C.changedBand x γ L))

def ReadsChangedBand (w : (C.changedBand x γ L).range) (g : V.dyadicGroup hs y) : Prop :=
  ∀ (z : C.C.M.Points) (p q : Path.Homotopic.Quotient (C.C.M.point x) z),
    (K.L.cover.monodromy q K.L.initial).val = (K.L.deck K.realizes w).map (K.L.cover.monodromy p K.L.initial).val →
      let t := C.changedLoops x γ (difference p q)
      ∃ hb : t ∈ V.genericPi hs y, S.mark m (V.shortBandPi hs y ⟨t,hb⟩) = S.mark m g ∧
        let A := action (V.dyadicMatrices hs y) d
        ∀ c j, j ≤ m → (A.wireRow c j 1).comp (A.wireAct c j (V.shortBandPi hs y ⟨t,hb⟩)) = A.wireRow c j g

theorem readsChangedBand (g : V.dyadicGroup hs y) :
    ∃ w, (g = 1 → w = 1) ∧ C.ReadsChangedBand x γ L K w g ∧ ∀ z : K.L.N.Ω,
      ∃ p q : Path.Homotopic.Quotient (C.C.M.point x) (K.L.A.map z),
        (K.L.cover.monodromy p K.L.initial).val = z ∧
        (K.L.cover.monodromy q K.L.initial).val = (K.L.deck K.realizes w).map z := by
  obtain ⟨b,hb,h⟩ := L.prescribed g
  obtain ⟨a,ha⟩ := C.changedLoops_onto x γ b
  let w := (C.changedBand x γ L).rangeRestrict (eta _ a)
  have hw : w.val = (L.label b).val := (C.changedBand_eta x γ L a).trans (congrArg (fun t => (L.label t).val) ha)
  refine ⟨w,fun he => Subtype.ext (hw.trans (congrArg Subtype.val (hb he))),?_,fun z => ?_⟩
  · intro z p q hh
    have he : (difference p q).toPath.trans p = q := by
      change (q.trans p.symm).trans p = q
      rw [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.trans_refl]
    have ht := K.L.prefix_deck K.realizes p (difference p q)
    have he' := congrArg (fun t : Path.Homotopic.Quotient (C.C.M.point x) z => (K.L.cover.monodromy t K.L.initial).val) he
    have hu := K.L.deck_injective K.realizes _ (ht.symm.trans (he'.trans hh))
    exact h _ (Subtype.ext ((C.changedBand_eta x γ L _).symm.trans ((congrArg Subtype.val hu).trans hw)))
  obtain ⟨p,hp⟩ := K.L.path_to z
  exact ⟨p,a.toPath.trans p,hp,(K.L.prefix_deck K.realizes p a).trans (congrArg _ hp)⟩

end
end ZilberPink.Coordinates.ProjectiveModel.SurjectiveCurve
