import ZilberPink.MeridianOrbitStable
import ZilberPink.CoverSpread
import ZilberPink.RelativeLineTransport

/-! A meridian calculation on one direct image controls arbitrary faithful spreads of the original base. -/

namespace ZilberPink.MeridianOrbit

open Set Filter Function Arithmetic Trace Energy Energy.Characters
open scoped Topology
noncomputable section

variable {r : ℕ} {X Y Z : Plane}

open Coordinates AffineLine ClosedFamily GroupRigidity RiemannCover.Inertia
open DirectImage ProjectiveModel

variable {A B : ModelObj} {q : ℕ} {f : A.X → B.X} {hf : A.M.RegularInCharts B.M f}
    (C : Charts hf q) (V : Variation A.M r)

theorem stable_of_directImage {y : B.X} (h : (C.push V).StableBetti y) (x : A.X) : V.StableBetti x := by
  obtain ⟨T,ht,g,hg,k,ρ,U,hu,he⟩ := h.pullback hf x
  let E := insertAt (K := ℂ) (r := r) (C.mark x)
  refine ⟨T,ht,g,hg,k,ρ,U*E,?_,fun u => ?_⟩
  · intro a b hab
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec] at hab
    exact insertAt_injective _ (hu hab)
  rw [←Matrix.mul_assoc,he,Matrix.mul_assoc,C.pi_mark V x,Matrix.mul_assoc]

variable {z : A.X} (D : FaithfulSpread A z) (R : A.M.LineRestriction)

theorem primitive_of_line {y : Space R.curve.P}
    (h : (R.variation V).StableBetti (A := plane R.curve.P) y) :
    D.HasPrimitiveInclusion V := by
  let x := R.curve.C.M.value R.curve.w
  obtain ⟨E⟩ := D.exists_at (R.curve.f x)
  obtain ⟨K,_,_⟩ := R.exists_transport x E
  have ht := stable_of_directImage (A := R.curve.C) (B := plane R.curve.P) R.charts (V.pullback R.curve.regular) h x
  have hh := (K.finite_iff_stableBetti _ x).mpr ht
  have he := (FaithfulSpread.finiteTraceOrbit_iff_pull R.curve.regular K E V (R.curve.loops_at x)).mp hh
  exact (D.finite_iff_primitive V).mp ((E.finite_iff_at D V).mp he)

/-- The circuit and the centralizer ranks are measured on the direct image on the line. -/
theorem primitive_of_meridians {x : Space R.curve.P} {n : ℕ} (b : MeridianCircuit (planePoint x) n)
    (hr : ∑ j, lieCodim (R.variation V) x
      ((R.variation V).loopMatrices (classicalLine R.curve.P) (planePoint x) (b.loop j)) ≤
      2 * (R.variation V).monodromyDimension x) :
    D.HasPrimitiveInclusion V :=
  primitive_of_line V D R (stable_betti (R.variation V) b hr x)

end
end ZilberPink.MeridianOrbit
