import ZilberPink.TensorMotionPower
import ZilberPink.PowerTraceRestriction

/-!
# Countably many ordinary returns from a power character identity
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Matrix AffineLine PathCover Infinitesimal ConjugateReturn HodgeSum Tannakian PlaneVariation LogDegree Equations.Filtered
namespace MovingSystem
variable {P : Finset ℂ} {x : punctured P} {r s : ℕ} (S : MovingSystem x r) (T : MovingSystem x s)
local notation "G" => FundamentalGroup (punctured P) x

open Arithmetic ScottMotion

theorem countable_values (hS : S.Pieces) {m : ℕ} (hm : 0 < m)
    (he : powerTrace m T.betti ∈ coefficients S.betti) (g : G) :
    (range fun a => (T.actedRep a g).trace).Countable := by
  obtain ⟨I,hi,c,hc⟩ := hS
  letI := hi
  let X := fun i => {a : AdjointMotion.Transport x // c a = i}
  let t := fun i (a : X i) => a.val
  let ρ := fun i (a : X i) => T.actedRep (t i a)
  have hf (i) := S.power_fg T (t i) (hc i (t i) fun a => a.property) he
  have h (i) := (finite_values_of_power (ρ i) hm (hf i) g).countable
  apply (countable_iUnion h).mono
  rintro _ ⟨a,rfl⟩
  exact mem_iUnion.mpr ⟨c a,⟨a,rfl⟩,rfl⟩

/-- The source weights and ranks may vary independently. The single
polynomial relation between characters uses only finitely many sources. -/
theorem of_plane_power {I : Type} {d : I → ℕ} (V : ∀ i, Variation (model P) (d i))
    (W : Variation (model P) s) (hV : ∀ i, OmitsDisks (V i) x) {m : ℕ} (hm : 0 < m)
    (h : powerTrace m (W.loopMatrices (classicalLine P) x) ∈ joint (fun i => (V i).loopMatrices (classicalLine P) x)) :
    OmitsDisks W x := by
  obtain ⟨_,U,hU,he⟩ := exists_joint V hV h
  apply CountableTraces.omitsDisks
  intro A b C hn
  rw [←betti_eq x C hn] at he
  exact (AdjointMotion.countable_iff C hn x).mpr fun g => U.countable_values (ofRealization x C hn) hU hm he g
end MovingSystem
end
end ZilberPink.Fuchsian
