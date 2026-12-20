import ZilberPink.ConjugateBelyiReduction
import ZilberPink.ConjugateClosureFinite
import ZilberPink.AACDeligne
import ZilberPink.MOFull

/-!
# Finitely many connection tests in each rank on the thrice-punctured sphere
-/

namespace ZilberPink.Fuchsian

open Coordinates Set AffineLine

theorem exists_threePointConnection_tests (x : Space {0,1}) :
    ∃ L : ∀ r, Finset (Variation (model {0,1}) r),
      (∀ r V, V ∈ L r → 3 ≤ r ∧ V.weight = 0 ∧
        V.FullMonodromyLie (smooth {0,1}) x ∧ V.data.p (whole (Space {0,1})) = 1) ∧
      (ThreePointConnections ↔ ∀ r V, V ∈ L r → ArithmeticConnection V) := by
  classical
  let P : Finset ℂ := {0,1}
  choose K hK hV using fun r => (model P).finite_full_variations (smooth P) r x
  let L := fun r => (K r).filter (fun V => 3 ≤ r ∧ V.data.p (whole (Space P)) = 1)
  refine ⟨L,?_,?_,?_⟩
  · intro r V h
    obtain ⟨hk,hr,hp⟩ := Finset.mem_filter.mp h
    exact ⟨hr,(hK r V hk).1,(hK r V hk).2,hp⟩
  · intro h r V hk
    exact h ⟨r,V,(hK r V (Finset.mem_filter.mp hk).1).1⟩
  intro h U
  obtain ⟨D⟩ := U.V.exists_monodromySplit_smooth (smooth P) x
  apply (ArithmeticConnection.iff_moving D algebraic_zero_one).mpr
  obtain ⟨W,hw,T,_⟩ := hV D.s D.moving.variation rfl D.fullLie
  suffices ha : ArithmeticConnection W from
    Legendre.ModularDescent.arithmetic_of_flat algebraic_zero_one ha T.change T.flat
  by_cases hr : D.s ≤ 2
  · exact .of_rank_le_two algebraic_zero_one W hr
  by_cases hp : W.data.p (whole (Space P)) = 0
  · exact .of_period_zero algebraic_zero_one hp
  have hn : 0 ≤ W.data.p (whole (Space P)) := Int.natCast_nonneg _
  have hd := W.period_le_sdim (whole (Space P))
  rw [sdim_whole] at hd
  exact h D.s W (Finset.mem_filter.mpr ⟨hw,by omega,by omega⟩)

end ZilberPink.Fuchsian
