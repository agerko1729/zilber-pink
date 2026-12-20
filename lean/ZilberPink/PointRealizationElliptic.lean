import ZilberPink.PointRealizationRepresentation
import ZilberPink.CMHeightMarking
import ZilberPink.LegendreModularOrbits
import ZilberPink.EllipticFactorLine
import ZilberPink.BFGraph

/-!
# Point realization of elliptic factors on the Legendre line

The elliptic parameters can be chosen afresh at each point
of the complex base. It suffices for the indicated quotients
to detect the parabolic condition on the point Lie algebra.
-/

namespace ZilberPink.Legendre.Factors

open Coordinates UpperCharts AffineLine Set
noncomputable section

private theorem exists_legendre {z : ℂ} (hz : 0 < z.im) :
    ∃ x : line.X, Related z ((Patch.pick (coord x)).value (coord x)) ∧
      (QuadraticSlope z ↔ QuadraticSlope ((Patch.pick (coord x)).value (coord x))) := by
  obtain ⟨x,hx,hx',g,hg⟩ := Delta.exists_period hz
  let v := (Patch.pick x).value x
  have hv : 0 < v.im := (Patch.pick x).positive_value (Patch.covers hx hx')
  have hq : Related v z := ⟨CM.modularChange g,(div_eq_iff
    (CM.row_ne (by rw [g.property]; exact zero_lt_one) hv)).mp hg⟩
  have he : Delta.J z = Delta.J v := (Delta.J_eq_iff hz hv).mpr ⟨g,hg⟩
  exact ⟨AffineLine.of x (by simp [twice,hx,hx']),hq.symm,
    fun h => Delta.quadratic_of_J_eq hv hz h he.symm,fun h => Delta.quadratic_of_J_eq hz hv h he⟩

private theorem classes_eq {I : Type} {u v : I → ℂ}
    (hr : ∀ i, Related (u i) (v i)) (hq : ∀ i, QuadraticSlope (u i) ↔ QuadraticSlope (v i)) :
    classes u = classes v := by
  have he (i j : I) : Related (u i) (u j) ↔ Related (v i) (v j) :=
    ⟨fun h => ((hr i).symm.trans h).trans (hr j),fun h => ((hr i).trans h).trans (hr j).symm⟩
  simp only [classes,he,hq]

variable {A B : ModelObj} {I : Type} [Finite I] {V : WeightedVariation A.M 1}
    {W : WeightedVariation B.M 1} {x : A.X} {y : B.X} {u v : I → ℂ}

theorem Decomposition.orbitMatch (P : Decomposition V.V.label (V.V.H x x) u)
    (Q : Decomposition W.V.label (W.V.H y y) v)
    (hr : ∀ i, Related (u i) (v i)) (hq : ∀ i, QuadraticSlope (u i) ↔ QuadraticSlope (v i)) :
    V.OrbitMatch W x y := by
  let C := V.externalPair W
  let b : (A.product B).X := ⟨x,y⟩
  let H : Decomposition C.V.label (C.V.H b b) (Sum.elim u v) := P.plus Q
  let f : I ⊕ I → I := Sum.elim id id
  have hf : Function.Surjective f := fun i => ⟨Sum.inl i,rfl⟩
  let K : Decomposition W.V.label (W.V.H y y) (v ∘ f) := Q.reindex f hf (fun _ => rfl)
  have he : classes (Sum.elim u v) = classes (v ∘ f) := classes_eq
    (fun i => by cases i with
      | inl j => exact hr j
      | inr j => exact Related.refl _)
    (fun i => by cases i with
      | inl j => exact hq j
      | inr j => exact Iff.rfl)
  change C.V.pointOrbitRank b = W.V.pointOrbitRank y
  rw [H.pointOrbitRank C.weight,K.pointOrbitRank W.weight,he]

theorem Decomposition.exists_orbitMatch {d : ℕ} {s : Fin d → ℂ}
    (P : Decomposition V.V.label (V.V.H x x) s) :
    ∃ y, V.OrbitMatch (ModelObj.origin.joint line standard d) x y := by
  choose a ha hb using fun i => exists_legendre (P.pos i)
  let D := ModelObj.origin
  let z : D.X := Classical.arbitrary _
  let y := D.powerMap D line id (fun i _ => a i) z
  let W := D.joint line standard d
  let v := fun i => (Patch.pick (AffineLine.coord (a i))).value (AffineLine.coord (a i))
  let R := (standardParameters.power D line d).factors y
  let f : Fin d → Fin d × Fin 1 := fun i => (i,0)
  have hf : Function.Surjective f := fun ⟨i,j⟩ => ⟨i,Prod.ext rfl (Subsingleton.elim _ _)⟩
  have Q : Decomposition W.V.label (W.V.H y y) v := by
    refine R.reindex f hf ?_
    intro i
    change v i = (Patch.pick (AffineLine.coord (D.slot line d i y))).value (AffineLine.coord (D.slot line d i y))
    rw [show D.slot line d i y = a i from D.slot_powerMap D line _ _ _ _]
  exact ⟨y,Decomposition.orbitMatch (W := W) P Q ha hb⟩

end
end ZilberPink.Legendre.Factors
