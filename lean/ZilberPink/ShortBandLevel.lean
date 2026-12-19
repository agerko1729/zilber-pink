import ZilberPink.ShortBandLoops
import ZilberPink.ShortBandDegree
import ZilberPink.ShortBandMarking
import ZilberPink.ShortBandCost

/-!
# A finite level detecting dyadic markings of geometric monodromy
-/

namespace ZilberPink.Coordinates.Variation

open Module Function Set Trace DyadicOrbit.MatrixRows ShortBand
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (x : X) {d : ℕ} (S : (action (V.dyadicMatrices hs x) d).Translates) (m : ℕ)

structure BandLevel where
  H : Type
  [group : Group H]
  [finite : Finite H]
  [top : TopologicalSpace H]
  [discrete : DiscreteTopology H]
  ρ : M.LoopCompletion x →* H
  continuous : Continuous ρ
  size : Nat.card ρ.range ≤ 2^((m+1)*exponent r d)
  reads : Reads S (V.genericPi hs x) (V.shortBandPi hs x) m ρ

attribute [instance] BandLevel.group BandLevel.finite BandLevel.top BandLevel.discrete

theorem exists_bandLevel : Nonempty (V.BandLevel hs x S m) := by
  obtain ⟨H,g,hf,ht,hd,ρ,hc,h,h'⟩ := exists_reading S (V.genericPi hs x) (V.shortBandPi hs x) m
  letI := g
  letI := hf
  letI := ht
  letI := hd
  exact ⟨⟨H,ρ,hc,h.trans (core_cost (V.genericPi_bound hs x) (finrank_le_monomials _ d) m),h'⟩⟩

namespace BandLevel
variable {V hs x S m} (L : V.BandLevel hs x S m)

def label (a : M.Loops x) : L.ρ.range := L.ρ.rangeRestrict (eta _ a)

theorem prescribed (g : V.dyadicGroup hs x) :
    ∃ a : M.Loops x, (g = 1 → L.label a = 1) ∧ ∀ b : M.Loops x, L.label b = L.label a →
      ∃ hb : b ∈ V.genericPi hs x, S.mark m (V.shortBandPi hs x ⟨b,hb⟩) = S.mark m g ∧
        let A := action (V.dyadicMatrices hs x) d
        ∀ c j, j ≤ m → (A.wireRow c j 1).comp (A.wireAct c j (V.shortBandPi hs x ⟨b,hb⟩)) = A.wireRow c j g := by
  obtain ⟨a,ha,hg⟩ : ∃ a : V.genericPi hs x, S.mark m (V.shortBandPi hs x a) = S.mark m g ∧ (g = 1 → a = 1) := by
    by_cases h : g = 1
    · exact ⟨1,by rw [h,map_one],fun _ => rfl⟩
    obtain ⟨a,ha⟩ := V.mark_ordinary hs x S m g
    exact ⟨a,ha,fun hg => (h hg).elim⟩
  exact ⟨a.val,fun h => by rw [hg h]; exact map_one (L.ρ.rangeRestrict.comp (eta _)),
    fun b hb => L.reads.transport g a ha b (congrArg Subtype.val hb)⟩

end BandLevel
end
end ZilberPink.Coordinates.Variation
