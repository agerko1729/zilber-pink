import ZilberPink.BBTFactor
import ZilberPink.ProjectiveFunctions
import ZilberPink.AnalyticChange

/-!
# Analytic function germs on a factored period closure
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open DomainQuotient ComplexGerms
namespace AlgebraicPeriodFactor

variable {hs : M.Smooth} {hΓ : V.monodromyGroup z ≤ Γ}
  (F : V.AlgebraicPeriodFactor hs hΓ N)

variable (hl : V.DomainLevel hs z Γ) (Y : Subvariety X)

def homeomorph : N.complexPart (F.regular.imageClosure Y : Set T) ≃ₜ V.periodClosure hΓ Y :=
  (F.closed.isEmbedding.homeomorphImage _).trans (.setCongr (F.closure_eq Y).symm)

theorem preserves :
    (N.partFunctions (F.regular.imageClosure Y : Set T)).PreservesGerms (V.periodFunctions hs hΓ hl Y)
      (F.homeomorph Y) := by
  let e := F.homeomorph Y
  let S := (F.regular.imageClosure Y : Set T)
  intro a v
  obtain ⟨j,k,L,g,b,hj,hg,hb,he⟩ := F.germs (N.value a.val)
  let p := N.partCoord S j
  let q := L.coord ∘ (Subtype.val : V.periodClosure hΓ Y → _)
  have hp : (e a).val ∈ L.region := L.mem
  change RelativeTest (e a) v ↔ _
  rw [L.relative_iff hp,N.partFunctions_iff S hj]
  change FactorsAt (B := TopCat.of (V.periodClosure hΓ Y)) q (e a) v ↔ FactorsAt p a (v ∘ e)
  rw [FactorsAt.pull (B := N.complexPart S) (C := TopCat.of (V.periodClosure hΓ Y)) e]
  have hh : ∀ᶠ u in 𝓝 a, g (p u) = q (e u) ∧ b (q (e u)) = p u :=
    (continuous_subtype_val.tendsto a).eventually he
  exact ⟨fun h => h.change hg (hh.mono fun _ h' => h'.1),
    fun h => h.change hb (hh.mono fun _ h' => h'.2)⟩

end AlgebraicPeriodFactor
end
end ZilberPink.Coordinates.Variation
