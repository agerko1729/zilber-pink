import ZilberPink.FrickeIdealDichotomy
import ZilberPink.FrickeIdealArithmetic

/-!
# Connected monodromy preserves the simple ideals of its moving Lie algebra
-/

namespace ZilberPink.Fuchsian

open Coordinates Matrix Module Set FrickeIdeal
open scoped Matrix.Norms.Elementwise
noncomputable section

namespace FrickeIdeal

private def mapsSubspace {s : ℕ} (U W : Submodule ℂ (Vec s)) : Submodule ℂ (Mat s) where
  carrier := {T | MapsTo T.mulVec U W}
  zero_mem' v _ := by simp
  add_mem' h h' v hv := by rw [add_mulVec];exact W.add_mem (h hv) (h' hv)
  smul_mem' c _ h v hv := by rw [smul_mulVec];exact W.smul_mem _ (h hv)

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m r : ℕ} {M : ProjectiveModel X m}
  {V : Variation M r} {hs : M.Smooth} {x : X} (D : V.MonodromySplit hs x)
  (J : LieIdeal ℂ (D.movingLie ℂ))

theorem preserves_on_connected (hj : IsAtom J) {S : Set (Mat D.s)}
    (hc : IsPreconnected S) (h : S ⊆ D.E.bracketGroup) (h₁ : 1 ∈ S) {T : Mat D.s} (ht : T ∈ S) :
    MapsTo T.mulVec (D.idealCoordinates J) (D.idealCoordinates J) := by
  let U := mapsSubspace (D.idealCoordinates J) (D.idealCoordinates J)
  let W := mapsSubspace (D.idealCoordinates J) (D.idealCoordinates J.killingCompl)
  have hu : (1 : Mat D.s) ∈ U := fun v hv => by rwa [one_mulVec]
  have ha : S ⊆ (U : Set (Mat D.s)) ∪ W := fun _ hx => atom_dichotomy D J hj (h hx)
  rcases ha ht with he|he
  · exact he
  obtain ⟨A,hA,hU,hW⟩ := isPreconnected_closed_iff.mp hc _ _ U.closed_of_finiteDimensional
    W.closed_of_finiteDimensional ha ⟨1,h₁,hu⟩ ⟨T,ht,he⟩
  exact (atom_exclusive D J hj (h hA).1 hU hW).elim

theorem preserves_of_preconnected (hj : IsAtom J) (hc : IsPreconnected (V.algebraicMonodromy x))
    (a : RationalChange D.s) (ha : a ∈ D.moving.variation.monodromyGroup x) :
    MapsTo a.l.mulVec (D.idealCoordinates J) (D.idealCoordinates J) := by
  let G := V.algebraicMonodromy x
  have hG := V.rational_algebraicMonodromy x
  have hr := IntegralEmbedding.regularHom_Ad D.monodromy hG (D.moving.based_algebraicMonodromy_le_normalizer D.monodromy)
  have hS : IsPreconnected (D.E.Ad '' G) := hc.image _ fun A hA =>
    (hr.analyticAt (hG.det_ne hA)).continuousAt.continuousWithinAt
  have hT : D.E.Ad '' G ⊆ D.E.bracketGroup := by
    rintro _ ⟨A,hA,rfl⟩
    apply GroupRigidity.monodromy_preserves_bracket D x
    apply D.moving.Ad_maps_algebraicMonodromy D.monodromy x
    rwa [V.based_algebraicMonodromy]
  refine preserves_on_connected D J hj hS hT ⟨1,hG.one_mem,hr.one⟩ ?_
  obtain ⟨γ,rfl⟩ := ha
  refine ⟨(V.transportChange γ).l,mem_matrixClosure _ ⟨γ,rfl⟩,?_⟩
  rw [← V.based_loop hs x γ,D.moving.Ad_transport]

end FrickeIdeal

open AffineLine
local notation "P" => Fricke.points

theorem ArithmeticConnection.three_point_connected_small {r : ℕ} (V : Variation (model P) r) (x : Space P)
    (hx : IsAlgebraic ℚ (planePoint x).val) (hc : IsPreconnected (V.algebraicMonodromy x))
    (h : V.monodromyDimension x ≤ 7) : ArithmeticConnection V := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) x
  refine three_point_no_permutation D x hx (D.rank_eq.trans_le h) ?_
  exact fun J hj => preserves_of_preconnected D J hj hc

theorem ArithmeticConnection.three_point_prime_small {r : ℕ} (V : Variation (model P) r) (x : Space P)
    (hx : IsAlgebraic ℚ (planePoint x).val) (hc : (MatrixWords.vanishing (V.algebraicMonodromy x)).IsPrime)
    (h : V.monodromyDimension x ≤ 7) : ArithmeticConnection V :=
  three_point_connected_small V x hx ((V.rational_algebraicMonodromy x).isPreconnected_of_prime hc) h

end
end ZilberPink.Fuchsian
