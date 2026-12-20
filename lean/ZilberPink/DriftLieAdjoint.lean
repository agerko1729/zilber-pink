import ZilberPink.DriftLieObstruction
import ZilberPink.SpinArithInner
import ZilberPink.AANLoopChange
import ZilberPink.GroupRigidityBracket

/-! Necessity of the infinitesimal test for an arithmetic moving adjoint at a transcendental parameter. -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame

open Matrix Coordinates AffineLine Filter Set Function
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z i : Space P}
  {D : V.MonodromySplit (smooth P) z} (E : ArithFrame D)

private theorem adjoint_in_point
    (hm : D.moving.variation.pointOrbitRank i = D.moving.variation.data.a (whole (Space P))) (u : Vec D.s) :
    D.E.adjointMap ℂ u ∈ D.moving.variation.pointLieSpace i := by
  let W := D.moving.variation
  letI := (model P).pathConnected_points
  let γ := PathConnectedSpace.somePath ((model P).point i) ((model P).point z)
  let T := W.transportChange γ
  have hT : T.l ∈ D.E.bracketGroup := ⟨T.det_left_ne_zero,D.transport_preserves_bracket γ⟩
  have he : W.genericGroup z = T.act '' W.markedGroup i i :=
    W.genericGroup_eq_transport (smooth P) (W.group_of_max_orbit_smooth (smooth P) (mem_univ i) hm) γ
  have hl : MapsTo (sandwich T.v T.l) (W.genericGroup z) (W.markedGroup i i) := by
    rw [he]
    rintro _ ⟨X,hX,rfl⟩
    change T.reverse.act (T.act X) ∈ W.markedGroup i i
    rwa [T.reverse_act]
  have ha : T.act (D.E.adjointMap ℂ u) ∈ lie (W.genericGroup z) := by
    rw [show T.act (D.E.adjointMap ℂ u) = D.E.adjointMap ℂ (T.l.mulVec u) by
      rw [GroupRigidity.adjoint_conjugate D.E hT,Matrix.inv_eq_right_inv T.lv];rfl]
    exact W.lie_algebraicMonodromy_le (smooth P) z (D.adjointMap_mem_monodromyLie _)
  have hh := sandwich_lie_of_mapsTo hl T.reverse.act_one ha
  change T.reverse.act (T.act (D.E.adjointMap ℂ u)) ∈ lie (W.markedGroup i i) at hh
  rw [T.reverse_act] at hh
  exact hh

theorem raw_in_point_of_max
    (hm : D.moving.variation.pointOrbitRank i = D.moving.variation.data.a (whole (Space P)))
    (δ : ArithmeticDerivation) : E.raw δ i (coord i) ∈ D.moving.variation.pointLieSpace i := by
  obtain ⟨u,he⟩ := (E.inner δ i).self_of_nhds.exists
  rw [←he]
  exact adjoint_in_point hm u

theorem maximal_iff_normalizes {δ : ArithmeticDerivation} (hd : δ (coord i) ≠ 0) :
    D.moving.variation.pointOrbitRank i = D.moving.variation.data.a (whole (Space P)) ↔
      E.raw δ i (coord i) ∈ lie (normalizer (D.moving.variation.pointLieSpace i)) :=
  ⟨fun hm => lie_normalizer_iff.mpr (GradingLie.closed_lie _ _ (E.raw_in_point_of_max hm δ)),
    fun he => (E.sample δ i).self_of_nhds.rank_of_normalizes ((E.site i).mono fun _ ht => ht.1) hd he⟩

theorem maximal_iff_in_point {δ : ArithmeticDerivation} (hd : δ (coord i) ≠ 0) :
    D.moving.variation.pointOrbitRank i = D.moving.variation.data.a (whole (Space P)) ↔
      E.raw δ i (coord i) ∈ D.moving.variation.pointLieSpace i :=
  ⟨fun hm => E.raw_in_point_of_max hm δ,
    fun he => (E.maximal_iff_normalizes hd).mpr (lie_normalizer_iff.mpr (GradingLie.closed_lie _ _ he))⟩

end
end ZilberPink.Fuchsian.SpinSquare.Permuted.ArithFrame
