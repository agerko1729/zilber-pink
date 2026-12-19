import ZilberPink.AdherenceOrbit
import ZilberPink.AdherenceImages
import ZilberPink.AdherenceCoordinates
import ZilberPink.AdherenceSubmersion
import ZilberPink.AdherenceGeneric

/-!
# Propagation in the actual arithmetic parameters of a family
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

open Separation Energy.Characters
variable (B : ModelObj) {q : ℕ} (D : Family B.M.Points q) (b : (D.sheets ℤ).Total)

/-- The separated case concerns the entire parameter group. -/
structure PropagationData where
  j : Fin B.n
  chart : B.M.rep (B.M.value b.proj) j ≠ 0
  S : Set (Vec B.n)
  U : Set (Vec B.n)
  analytic : ZerosAt S (B.M.chart j (B.M.value b.proj))
  member : B.M.chart j (B.M.value b.proj) ∈ S
  near : U ∈ 𝓝 (B.M.chart j (B.M.value b.proj))
  belongs : S ∩ U ⊆ affineParameters B j
  leaves : RestartCover S U
  approaches : ∀ y ∈ S ∩ U, (∃ i, ¬ IsAlgebraic ℚ (y i)) → Nonempty (ApproachingTwists S y)
  separated : ∀ᶠ c in 𝓝 b, B.M.rep (B.M.value c.proj) j ≠ 0 →
    B.M.chart j (B.M.value c.proj) ∈ S → SeparatedOn (affineParameters B j) (B.M.chart j (B.M.value c.proj)) →
    ((D.sheets ℤ).reached c c.proj).Finite

variable {B D b} (P : PropagationData B D b)

theorem PropagationData.frequently_separated (hg : B.M.arithmeticClosure {B.M.value b.proj} = univ) :
    ∃ᶠ c in 𝓝 b, B.M.rep (B.M.value c.proj) P.j ≠ 0 ∧
      B.M.chart P.j (B.M.value c.proj) ∈ P.S ∧
      SeparatedOn (affineParameters B P.j) (B.M.chart P.j (B.M.value c.proj)) := by
  have hi (y) (hy : y ∈ P.S ∩ P.U) (h : IsolatedBySlice P.S y) (j) : IsAlgebraic ℚ (y j) := by
    by_contra hn
    obtain ⟨R⟩ := P.approaches y hy ⟨j,hn⟩
    exact R.not_isolated h
  have h := P.analytic.frequently_separated P.member P.near (generic_chart B P.j P.chart hg)
    P.belongs P.leaves hi
  intro hn
  have hp := (D.sheets ℤ).covering.isOpenMap.image_mem_nhds hn
  obtain ⟨W,hW,he⟩ := ((B.M.eventually_point_iff _ _).mp hp).in_chart P.chart
  obtain ⟨z,⟨hs,ht⟩,hz⟩ := (h.and_eventually hW).exists
  obtain ⟨y,hy,rfl⟩ := P.belongs hs
  obtain ⟨c,hc,hcy⟩ := he y hy hz
  have he' : B.M.value c.proj = y := congrArg B.M.value hcy
  apply hc
  rw [he']
  exact ⟨hy,hs.1,ht⟩


include P in
theorem PropagationData.finiteIndex [LocPathConnectedSpace B.M.Points]
    (hg : B.M.arithmeticClosure {B.M.value b.proj} = univ) : (D.stabilizer b).FiniteIndex := by
  letI := Equation.path_local (D.sheets ℤ).covering.isLocalHomeomorph
  have hj : ∀ᶠ a in 𝓝 b, Joined b a := (IsOpen.pathComponent b).mem_nhds (Joined.refl _)
  obtain ⟨c,⟨hc,hs,ht⟩,he,hj⟩ := ((P.frequently_separated hg).and_eventually (P.separated.and hj)).exists
  rw [Subgroup.finiteIndex_iff,D.index_joined hj,D.index_eq_card]
  exact ((ncard_pos (he hc hs ht)).mpr ⟨c.label,Joined.refl _⟩).ne'

end
end ZilberPink.ComplexGerms
