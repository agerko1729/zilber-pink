import ZilberPink.MeridianOrbitCircuit
import ZilberPink.AdjointMeridianLie
import ZilberPink.LowFamilyVertical

/-! The split sequence in the coordinates of the original integral variation. -/

namespace ZilberPink.MeridianOrbit

open Set Filter Function Arithmetic Trace Energy Energy.Characters
open scoped Topology
noncomputable section

variable {r : ℕ} {X Y Z : Plane}

open Coordinates AffineLine ClosedFamily RiemannCover.Inertia

variable {B : Type} [TopologicalSpace B] {q n : ℕ} (D : Family B q) (x : B)

abbrev center := ClosedFamily.mark (D.X x).w

def inclusion : (model (D.X x).P).Loops (center D x) →* FundamentalGroup D.Tube (D.mark x) := (D.vertical x).comp (planeLoops (center D x))

theorem split : SplitExact (inclusion D x) (D.projLoops x) (D.sectionLoops x) := by
  let S := D.splitExact x
  refine ⟨S.faithful.comp (planeLoops_bijective (center D x)).1,?_,S.split⟩
  rw [← S.exact_range]
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    exact ⟨planeLoops (center D x) u,rfl⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨u,hu⟩ := (planeLoops_bijective (center D x)).2 t
  exact ⟨u,congrArg (D.vertical x) hu⟩

theorem intertwine (g : FundamentalGroup B x) (u : (model (D.X x).P).Loops (center D x)) :
    planeLoops (center D x) ((split D x).conjugation (D.sectionLoops x g) u) = D.action x g (planeLoops (center D x) u) :=
  (D.splitExact x).faithful (((split D x).conjugation_val (D.sectionLoops x g) u).trans
    ((D.splitExact x).conjugation_val (D.sectionLoops x g) (planeLoops (center D x) u)).symm)

theorem circuit_eq (b : MeridianCircuit (planePoint (center D x)) n) (j : Fin n) :
    planeLoops (center D x) (circuitLoop b j) = b.loop j :=
  (MulEquiv.ofBijective (planeLoops (center D x)) (planeLoops_bijective (center D x))).apply_symm_apply _

theorem reorders_model (b : MeridianCircuit (planePoint (center D x)) n) (g : FundamentalGroup B x) :
    Reorders ((split D x).conjugation (D.sectionLoops x g)) (circuitLoop b) := by
  obtain ⟨e,he⟩ := reorders_family D x b g
  refine ⟨e,fun j => ?_⟩
  obtain ⟨t,ht⟩ := he j
  obtain ⟨u,hu⟩ := (planeLoops_bijective (center D x)).2 t
  refine ⟨u,(planeLoops_bijective (center D x)).1 ?_⟩
  rw [intertwine,map_mul,map_mul,map_inv,hu,circuit_eq D x b,circuit_eq D x b]
  exact ht

variable (V : Variation (model (D.X x).P) r)

theorem trace_eq (u : (model (D.X x).P).Loops (center D x)) :
    D.hodgeTrace x V (planeLoops (center D x) u) = (V.integerPiMatrices (center D x) u).trace := by
  apply Family.readTrace_eq
  change (V.loopMatrices _ (planePoint (center D x)) _).trace = _
  rw [planeLoops_matrix,← V.integerPiMatrices_cast,← AddMonoidHom.map_trace]
  rfl

theorem orbit_of_model (hf : (traceOrbit (split D x).conjugation (fun g => (V.integerPiMatrices (center D x) g).trace)).Finite) :
    D.FiniteHodgeOrbit x V := by
  let f := fun u : (D.X x).G → ℤ => u ∘ planeLoops (center D x)
  have hi : Injective f := by
    intro a b h
    funext y
    obtain ⟨u,rfl⟩ := (planeLoops_bijective (center D x)).2 y
    exact congrFun h u
  refine Finite.of_injOn ?_ hi.injOn hf
  rintro _ ⟨b,rfl⟩
  refine ⟨D.sectionLoops x b,funext fun u => ?_⟩
  change (V.integerPiMatrices (center D x) ((split D x).conjugation (D.sectionLoops x b) u)).trace = D.hodgeTrace x V (D.action x b (planeLoops (center D x) u))
  rw [←intertwine]
  exact (trace_eq D x V _).symm

end
end ZilberPink.MeridianOrbit
