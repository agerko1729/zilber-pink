import ZilberPink.IsogenyHeightBits
import ZilberPink.PointMotionEscape

/-!
# Height witnesses for elliptic powers under subpower determinant bit lengths

The interior jet and escaping sequence tests remain separate
assumptions for the transfer to finiteness.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open Factors
variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {I J : Type}
    {V : WeightedVariation M 1} {u : X → I → ℂ}
open Filter ModelObj
variable [Finite I] [IrreducibleSpace X]

theorem Presentation.witnesses (h : Presentation V u) (hM : M.StableOverAlgebraics) (hc : Costs M u)
    (hD : DeterminantBits) (A : Set X) : V.V.HasPointHeightWitnesses A := by
  obtain ⟨t,ht⟩ := hc
  obtain ⟨N,hN⟩ := h.intrinsicHeight
  obtain ⟨H,hH,he⟩ := hD.control (2*(t+1)) (by omega)
  refine ⟨fun b => H b * N,hH.mul (subpower_const tendsto_id _),?_⟩
  filter_upwards [eventually_ge_atTop 2,he] with b hb he Y _ _ x hx hs
  let Z := M.pointsOf (fun _ => x) 0
  have hz := hM.defined_of_chartBounded hs
  have hg := (M.chartCost_le_iff hz b).mpr hs
  have hq : pointBudget M x ≤ b^2 := by unfold pointBudget; nlinarith only [hb,hg]
  have hh : pointBudget M x ^ t ≤ b^(2*(t+1)) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hq _).trans (Nat.pow_le_pow_right (by nlinarith only [hb]) (by omega))
  have hv := he.2 (u x) (h.1 x) (fun i => (ht x hz i).mono hh)
  refine ⟨Z,Set.mem_singleton x,V.V.domain_mono (show Z ≤ Y from Set.singleton_subset_iff.mpr hx),?_⟩
  rw [pow_mul]
  exact hN (Set.mem_singleton x) (maximal_at_singleton V.V x) (Nat.le_self_pow he.1.ne' 2) hv

theorem standard_power_witnesses (D : ModelObj) (hD : D.M.StableOverAlgebraics) (k : ℕ)
    (h : DeterminantBits) (A : Set (D.power line k).X) : (D.joint line standard k).V.HasPointHeightWitnesses A :=
  (presentation_standard.power D line k).witnesses (D.power_stable line hD stable_line k)
    (costs_standard.power D line hD stable_line k) h A

open PeriodSquare in
theorem square_power_witnesses (D : ModelObj) (hD : D.M.StableOverAlgebraics) (k : ℕ)
    (h : DeterminantBits) (A : Set (D.power plane k).X) : (D.joint plane weightedPair k).V.HasPointHeightWitnesses A :=
  (presentation_square.power D plane k).witnesses (D.power_stable plane hD stable_plane k)
    (costs_square.power D plane hD stable_plane k) h A

theorem DeterminantBits.regularParametersFinite (h : DeterminantBits)
    (hj : ∀ k, let S := origin.power line k
      let W := (origin.joint line standard k).V
      ∀ A, Chow.DefinedOverAlgebraics S.M.chow A → W.HasDropJetPatches A ∧ S.MotionEscapeTest W A) :
    RegularParametersFinite := by
  apply regularParametersFinite_iff_defined.mpr
  intro k A hA
  obtain ⟨hp,he⟩ := hj k A hA
  exact finite_descent_of_displaced_jets (origin.power_stable line origin_stable stable_line k) hA hp
    (standard_power_witnesses origin origin_stable k h A) he

end
end ZilberPink.Legendre.IsogenyHeight
