import ZilberPink.ShortBandCurve
import ZilberPink.AALArithmeticCurve

/-!
# Reading ambient monodromy along a surjective arithmetic curve
-/

namespace ZilberPink.Coordinates.ProjectiveModel.SurjectiveCurve

open Set Function Module Filter Trace Variation.BandLevel DyadicOrbit.MatrixRows
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (C : M.SurjectiveCurve) (x : C.C.X) {V : Variation M r} {hs : M.Smooth} {d m : ℕ}
    {S : (action (V.dyadicMatrices hs (C.f x)) d).Translates} (L : V.BandLevel hs (C.f x) S m)

def pulledBand : C.C.M.LoopCompletion x →* L.H := L.ρ.comp (C.regular.completed x)

theorem pulledBand_continuous : Continuous (C.pulledBand x L) :=
  L.continuous.comp (completedMap_continuous _)

theorem pulledBand_range : (C.pulledBand x L).range = L.ρ.range := by
  have hs := completedMap_surjective _ (C.loops_at (C.C.M.point x))
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩
    exact ⟨_,rfl⟩
  rintro _ ⟨v,rfl⟩
  obtain ⟨w,rfl⟩ := hs v
  exact ⟨w,rfl⟩

theorem pulledBand_eta (a : C.C.M.Loops x) : C.pulledBand x L (eta _ a) = (L.label (C.regular.loops x a)).val :=
  congrArg L.ρ (completedMap_eta _ a)

variable {hG : C.proj.Arithmetic} {hx : C.C.M.AlgebraicPoint x} (K : hG.KernelAt hx (C.pulledBand x L))

def ReadsBand (w : (C.pulledBand x L).range) (g : V.dyadicGroup hs (C.f x)) : Prop :=
  ∀ (z : C.C.M.Points) (p q : Path.Homotopic.Quotient (C.C.M.point x) z),
    (K.L.cover.monodromy q K.L.initial).val = (K.L.deck K.realizes w).map (K.L.cover.monodromy p K.L.initial).val →
      let t := C.regular.loops x (difference p q)
      ∃ hb : t ∈ V.genericPi hs (C.f x), S.mark m (V.shortBandPi hs (C.f x) ⟨t,hb⟩) = S.mark m g ∧
        let A := action (V.dyadicMatrices hs (C.f x)) d
        ∀ c j, j ≤ m → (A.wireRow c j 1).comp (A.wireAct c j (V.shortBandPi hs (C.f x) ⟨t,hb⟩)) = A.wireRow c j g

theorem readsBand (g : V.dyadicGroup hs (C.f x)) :
    ∃ w, (g = 1 → w = 1) ∧ C.ReadsBand x L K w g ∧ ∀ z : K.L.N.Ω,
      ∃ p q : Path.Homotopic.Quotient (C.C.M.point x) (K.L.A.map z),
        (K.L.cover.monodromy p K.L.initial).val = z ∧
        (K.L.cover.monodromy q K.L.initial).val = (K.L.deck K.realizes w).map z := by
  obtain ⟨b,hb,h⟩ := L.prescribed g
  obtain ⟨a,ha⟩ := C.loops_at (C.C.M.point x) b
  change C.regular.loops x a = b at ha
  let w := (C.pulledBand x L).rangeRestrict (eta _ a)
  have hw : w.val = (L.label b).val := (C.pulledBand_eta x L a).trans (congrArg (fun t => (L.label t).val) ha)
  refine ⟨w,fun he => Subtype.ext (hw.trans (congrArg Subtype.val (hb he))),?_,fun z => ?_⟩
  · intro y p q hh
    have he : (difference p q).toPath.trans p = q := by
      change (q.trans p.symm).trans p = q
      rw [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.trans_refl]
    have ht := K.L.prefix_deck K.realizes p (difference p q)
    have he' := congrArg (fun t : Path.Homotopic.Quotient (C.C.M.point x) y => (K.L.cover.monodromy t K.L.initial).val) he
    have hu := K.L.deck_injective K.realizes _ (ht.symm.trans (he'.trans hh))
    exact h _ (Subtype.ext ((C.pulledBand_eta x L _).symm.trans ((congrArg Subtype.val hu).trans hw)))
  obtain ⟨p,hp⟩ := K.L.path_to z
  exact ⟨p,a.toPath.trans p,hp,(K.L.prefix_deck K.realizes p a).trans (congrArg _ hp)⟩

end
end ZilberPink.Coordinates.ProjectiveModel.SurjectiveCurve
