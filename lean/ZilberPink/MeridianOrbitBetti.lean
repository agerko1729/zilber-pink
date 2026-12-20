import ZilberPink.MeridianOrbitFamily
import ZilberPink.TubeInductionInclusion
import ZilberPink.RelativeLinePoint

/-! A finite geometric orbit embeds the entire original lattice in a representation of the tube group. -/

namespace ZilberPink.MeridianOrbit

open Set Filter Function Arithmetic Trace Energy Energy.Characters
open scoped Topology
noncomputable section

variable {r : ℕ} {X Y Z : Plane}

open Coordinates AffineLine ClosedFamily

variable {B : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q) (x : B)
    (V : Variation (model (D.X x).P) r)

theorem complex_orbit (hf : D.FiniteHodgeOrbit x V) :
    (traceOrbit (split D x).conjugation (matrixTrace (V.piMatrices ((model (D.X x).P).point (center D x))))).Finite := by
  let z := center D x
  let A := V.piMatrices ((model (D.X x).P).point z)
  let S := split D x
  have h (g t) : matrixTrace A (g*t*g⁻¹) = matrixTrace A t := by
    unfold matrixTrace
    rw [map_mul,map_mul,Matrix.trace_mul_comm,←mul_assoc,←map_mul,inv_mul_cancel,map_one,one_mul]
  have hu : (traceOrbit S.conjugation (matrixTrace A)).Finite := by
    rw [Conjugation.section_orbit S _ h]
    let f := fun t : (D.X x).G → ℤ => (Int.castRingHom ℂ) ∘ t ∘ planeLoops z
    refine (hf.image f).subset ?_
    rintro _ ⟨b,rfl⟩
    refine ⟨_,mem_range_self b,funext fun u => ?_⟩
    change (D.hodgeTrace x V (D.action x b (planeLoops z u)):ℂ) = (A (S.conjugation (D.sectionLoops x b) u)).trace
    rw [←intertwine]
    rw [trace_eq D x V]
    change (Int.castRingHom ℂ) _ = _
    rw [AddMonoidHom.map_trace,V.integerPiMatrices_cast]
  exact hu

theorem exists_primitive (hf : D.FiniteHodgeOrbit x V) :
    ∃ (k : ℕ) (ρ : FundamentalGroup D.Tube (D.mark x) →* Square ℤ k) (T : Matrix (Fin k) (Fin r) ℤ)
      (R : Matrix (Fin r) (Fin k) ℤ), R * T = 1 ∧ ∀ u, ρ (inclusion D x u) * T = T * V.integerPiMatrices (mark (D.X x).w) u := by
  exact (split D x).exists_primitive_inclusion (V.integerPiMatrices (center D x))
    (V.piMatrices ((model (D.X x).P).point (center D x))) (V.integerPiMatrices_cast (center D x))
    (V.piMatrices_separates (A := plane (D.X x).P) (center D x)) (complex_orbit D x V hf)

open TubeModel Family.VerticalLift
variable {M : ModelObj} {ht : M.M.StableOverAlgebraics} {v : Fin q → RelativeLine.Site ht}
    {F : Family M.M.Points q} (h : Presents v F) (t : M.M.Points)
    (W : Variation (model (F.X t).P) r)

include h in
theorem stable_of_finite (hf : F.FiniteHodgeOrbit t W) :
    W.StableBetti (A := plane (F.X t).P) (ClosedFamily.mark (F.X t).w) := by
  obtain ⟨k,ρ,T,R,he,hρ⟩ := exists_primitive F t W hf
  let z := ClosedFamily.mark (F.X t).w
  let a := Int.castRingHom ℂ
  let τ := a.mapMatrix.toMonoidHom.comp (ρ.comp (tubeLoops (x := t) h))
  have hj (u : (model (F.X t).P).Loops z) : tubeLoops h ((h.fiber_regular t).loops z u) = inclusion F t u := by
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective u.toPath
    change FundamentalGroup.fromPath (.mk γ) = u at hγ
    subst u
    rfl
  have hh : R.map a * T.map a = 1 := by rw [←Matrix.map_mul,he];simp
  refine ⟨obj v,stable v,h.fiber t,h.fiber_regular t,k,τ,T.map a,?_,?_⟩
  · apply LeftInverse.injective (g := (R.map a).mulVec)
    intro u
    rw [Matrix.mulVec_mulVec,hh,Matrix.one_mulVec]
  intro u
  change (ρ (tubeLoops h ((h.fiber_regular t).loops z u))).map a * T.map a = _
  rw [hj,←W.integerPiMatrices_cast,←Matrix.map_mul,←Matrix.map_mul,hρ]

end
end ZilberPink.MeridianOrbit
