import ZilberPink.PrescribedKernel
import ZilberPink.ParallelBasepoint

/-!
# Which ambient markings can be read by loops on a prescribed curve?
-/

namespace ZilberPink.Coordinates

open Set Function Filter Module PathCover ProjectiveModel PrimeChart
open RiemannCover GaloisPacket LevelReturn Precision Locus Separation
open scoped Topology
noncomputable section

namespace PrescribedCurve.Mark

open Trace Variation.BandLevel DyadicOrbit.MatrixRows

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n q r d : ℕ} {M : ProjectiveModel X q}
    {C : PrescribedCurve n} (B : C.Mark) {y : X} (φ : C.M.Loops B.x →* M.Loops y)
    {V : Variation M r} {hs : M.Smooth} (S : (action (V.dyadicMatrices hs y) d).Translates) (m : ℕ)

/-- Visibility is tested only to the specified number of digits. -/
def Visible (g : V.dyadicGroup hs y) : Prop :=
  ∃ (a : C.M.Loops B.x) (h : φ a ∈ V.genericPi hs y), S.mark m (V.shortBandPi hs y ⟨φ a,h⟩) = S.mark m g

theorem visible_of_onto (h : Surjective φ) (g : V.dyadicGroup hs y) : B.Visible φ S m g := by
  obtain ⟨a,ha⟩ := V.mark_ordinary hs y S m g
  obtain ⟨b,hb⟩ := h a.val
  exact ⟨b,hb.symm ▸ a.property,by simpa only [hb] using ha⟩

variable {S m} (L : V.BandLevel hs y S m)

def restrictBand : C.M.LoopCompletion B.x →* L.H := L.ρ.comp (completedMap φ)

theorem continuous_restrictBand : Continuous (B.restrictBand φ L) := L.continuous.comp (completedMap_continuous _)

theorem restrictBand_size : Nat.card (B.restrictBand φ L).range ≤ Nat.card L.ρ.range := by
  have h : (B.restrictBand φ L).range ≤ L.ρ.range := by rintro _ ⟨t,rfl⟩; exact ⟨_,rfl⟩
  exact Nat.card_le_card_of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)

theorem restrictBand_eta (a : C.M.Loops B.x) : B.restrictBand φ L (eta _ a) = (L.label (φ a)).val :=
  congrArg L.ρ (completedMap_eta _ a)

theorem visible_of_finite_image (h : ∀ a, ∃ b, L.label (φ b) = L.label a) (g : V.dyadicGroup hs y) :
    B.Visible φ S m g := by
  obtain ⟨a,_,ha⟩ := L.prescribed g
  obtain ⟨b,hb⟩ := h a
  obtain ⟨ht,hm,_⟩ := ha _ hb
  exact ⟨b,ht,hm⟩

variable (K : C.arithmetic.KernelAt B.algebraic (B.restrictBand φ L))

def Reads (w : (B.restrictBand φ L).range) (g : V.dyadicGroup hs y) : Prop :=
  ∀ (z : C.M.Points) (p q : Path.Homotopic.Quotient (C.M.point B.x) z),
    (K.L.cover.monodromy q K.L.initial).val = (K.L.deck K.realizes w).map (K.L.cover.monodromy p K.L.initial).val →
      let t := φ (difference p q)
      ∃ hb : t ∈ V.genericPi hs y, S.mark m (V.shortBandPi hs y ⟨t,hb⟩) = S.mark m g ∧
        let A := action (V.dyadicMatrices hs y) d
        ∀ c j, j ≤ m → (A.wireRow c j 1).comp (A.wireAct c j (V.shortBandPi hs y ⟨t,hb⟩)) = A.wireRow c j g

def Realizes (g : V.dyadicGroup hs y) : Prop :=
  ∃ w, (g = 1 → w = 1) ∧ B.Reads φ L K w g ∧ ∀ z : K.L.N.Ω,
    ∃ p q : Path.Homotopic.Quotient (C.M.point B.x) (K.L.A.map z),
      (K.L.cover.monodromy p K.L.initial).val = z ∧
      (K.L.cover.monodromy q K.L.initial).val = (K.L.deck K.realizes w).map z

theorem visible_iff (g : V.dyadicGroup hs y) : B.Visible φ S m g ↔ B.Realizes φ L K g := by
  constructor
  · intro h
    obtain ⟨a,ha,hg,h₁⟩ : ∃ (a : C.M.Loops B.x) (h : φ a ∈ V.genericPi hs y),
        S.mark m (V.shortBandPi hs y ⟨φ a,h⟩) = S.mark m g ∧ (g = 1 → a = 1) := by
      by_cases he : g = 1
      · refine ⟨1,by rw [map_one]; exact (V.genericPi hs y).one_mem,?_,fun _ => rfl⟩
        have h' : ∀ h, (⟨φ 1,h⟩ : V.genericPi hs y) = 1 := fun _ => Subtype.ext (map_one φ)
        rw [h',map_one,he]
      obtain ⟨a,ha,hg⟩ := h
      exact ⟨a,ha,hg,fun h => (he h).elim⟩
    let w := (B.restrictBand φ L).rangeRestrict (eta _ a)
    refine ⟨w,fun he => ?_,?_,fun z => ?_⟩
    · unfold w
      rw [h₁ he,map_one,map_one]
    · intro z p q hh
      have he : (difference p q).toPath.trans p = q := by
        change (q.trans p.symm).trans p = q
        rw [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.trans_refl]
      have ht := K.L.prefix_deck K.realizes p (difference p q)
      have he' := congrArg (fun t : Path.Homotopic.Quotient (C.M.point B.x) z => (K.L.cover.monodromy t K.L.initial).val) he
      have hu := K.L.deck_injective K.realizes _ (ht.symm.trans (he'.trans hh))
      exact L.reads.transport g ⟨φ a,ha⟩ hg _ ((B.restrictBand_eta φ L _).symm.trans
        ((congrArg Subtype.val hu).trans (B.restrictBand_eta φ L a)))
    obtain ⟨p,hp⟩ := K.L.path_to z
    exact ⟨p,a.toPath.trans p,hp,(K.L.prefix_deck K.realizes p a).trans (congrArg _ hp)⟩
  rintro ⟨w,_,h,he⟩
  obtain ⟨p,q,hp,hq⟩ := he K.L.initial.val
  obtain ⟨ha,hb,_⟩ := h _ p q (hq.trans (congrArg _ hp.symm))
  exact ⟨_,ha,hb⟩

end PrescribedCurve.Mark
end
end ZilberPink.Coordinates
