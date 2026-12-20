import ZilberPink.ScalarOrbitInteger
import ZilberPink.RelativeLinePoint

/-! The scalar tests characterize Betti realization on stable models for each faithful spread. -/

namespace ZilberPink.ScalarOrbit

open Set Filter Function Arithmetic Trace
open scoped Topology
noncomputable section

variable {r : ℕ} {G Γ Y : Type} [Group G] [Group Γ] [Group Y] [TopologicalSpace Y]

open Coordinates

variable {A : ModelObj} {z : A.X} (D : FaithfulSpread A z) (V : Variation A.M r)

def spreadTable : Table D.total (A.M.Loops z) :=
  ordinary D.splitExact.conjugation (fun y => (V.integerPiMatrices z y).trace)

theorem spread_criteria (t : A.X) {S : Set (A.M.Loops z)} (hg : Submonoid.closure S = ⊤) (hs : S.Finite) :
    Criteria (spreadTable D V) S r (V.StableBetti t)
      (traceOrbit D.splitExact.conjugation (matrixTrace (FaithfulSpread.matrices (z := z) V ℚ))).ncard := by
  let f := fun y => (V.integerPiMatrices z y).trace
  have he : matrixTrace (FaithfulSpread.matrices (z := z) V ℚ) = (Int.castRingHom ℚ) ∘ f :=
    funext fun y => (AddMonoidHom.map_trace (Int.castRingHom ℚ) _).symm
  obtain ⟨hf,hn⟩ := map_orbit D.splitExact.conjugation (Int.castRingHom ℚ) Int.cast_injective f
  rw [←D.finite_iff_stableBetti V t,FaithfulSpread.FiniteTraceOrbit,he,hf,hn]
  exact integer_criteria _ f (V.integerPiMatrices z) (fun _ => rfl) hg hs

end
end ZilberPink.ScalarOrbit
