import ZilberPink.ShortBandPath
import ZilberPink.ShortBandLevel
import ZilberPink.LevelReturnKernel

/-!
# Reading the enlarged lattice along paths to a translated lift
-/

namespace ZilberPink.Coordinates.Variation.BandLevel

open Function Set Module Trace DyadicOrbit.MatrixRows
noncomputable section
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} {hG : G.Arithmetic} {x : X} {hx : M.AlgebraicPoint x}
    {V : Variation M r} {hs : M.Smooth} {d m : ℕ} {S : (action (V.dyadicMatrices hs x) d).Translates}
    (L : V.BandLevel hs x S m) (K : hG.KernelAt hx L.ρ)

/-- The loop follows the second path and returns along the first. -/
def difference {Y : Type} [TopologicalSpace Y] {u v : Y} (p q : Path.Homotopic.Quotient u v) : FundamentalGroup Y u :=
  FundamentalGroup.fromPath (q.trans p.symm)

theorem difference_label {y : M.Points} (p q : Path.Homotopic.Quotient (M.point x) y) (w : L.ρ.range)
    (h : (K.L.cover.monodromy q K.L.initial).val =
      (K.L.deck K.realizes w).map (K.L.cover.monodromy p K.L.initial).val) : L.label (difference p q) = w := by
  have he : (difference p q).toPath.trans p = q := by
    change (q.trans p.symm).trans p = q
    rw [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.trans_refl]
  have ht := K.L.prefix_deck K.realizes p (difference p q)
  have he' := congrArg (fun z : Path.Homotopic.Quotient (M.point x) y => (K.L.cover.monodromy z K.L.initial).val) he
  exact K.L.deck_injective K.realizes _ (ht.symm.trans (he'.trans h))

def ReadsAt (w : L.ρ.range) (g : V.dyadicGroup hs x) : Prop :=
  ∀ (y : M.Points) (p q : Path.Homotopic.Quotient (M.point x) y),
    (K.L.cover.monodromy q K.L.initial).val = (K.L.deck K.realizes w).map (K.L.cover.monodromy p K.L.initial).val →
      ∃ hb : difference p q ∈ V.genericPi hs x, S.mark m (V.shortBandPi hs x ⟨difference p q,hb⟩) = S.mark m g ∧
        let A := action (V.dyadicMatrices hs x) d
        ∀ c j, j ≤ m → (A.wireRow c j 1).comp (A.wireAct c j (V.shortBandPi hs x ⟨difference p q,hb⟩)) = A.wireRow c j g

theorem readsAt (g : V.dyadicGroup hs x) :
    ∃ w, (g = 1 → w = 1) ∧ L.ReadsAt K w g ∧ ∀ z : K.L.N.Ω,
      ∃ p q : Path.Homotopic.Quotient (M.point x) (K.L.A.map z),
        (K.L.cover.monodromy p K.L.initial).val = z ∧
        (K.L.cover.monodromy q K.L.initial).val = (K.L.deck K.realizes w).map z := by
  obtain ⟨a,ha,h⟩ := L.prescribed g
  refine ⟨L.label a,ha,fun _ p q he => h _ (L.difference_label K p q _ he),fun z => ?_⟩
  obtain ⟨p,hp⟩ := K.L.path_to z
  exact ⟨p,a.toPath.trans p,hp,(K.L.prefix_deck K.realizes p a).trans (congrArg _ hp)⟩

end
end ZilberPink.Coordinates.Variation.BandLevel
