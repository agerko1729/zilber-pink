import ZilberPink.FFMinimum
import ZilberPink.FlatFlag
import ZilberPink.PolarizationSum

/-!
# Frozen fibers for a summand of period rank zero

The markings and the splitting columns of the constant
summand may vary. Its filtration is locally constant in
a flat marking and any fiber transports rationally to any
other. The local quotients used here need not glue globally.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}

namespace Variation

variable (V : Variation M r) (hs : M.Smooth) (hp : V.data.p (whole X) = 0)
include hs hp

theorem near_torusOperator_eq_of_period_zero {i x : X} (hi : x ∈ V.patch i) :
    M.Near x (fun y => y ∈ V.patch i ∧ ∀ z, torusOperator V.weight V.label (V.H i y) z =
      torusOperator V.weight V.label (V.H i x) z) := by
  obtain ⟨A⟩ := hs.2.exists_local_plot x
  have h₀ : A.g 0 ∈ V.patch i := A.center.symm ▸ hi
  have hf := V.eventually_step_eq_of_period_zero hp A.plot A.lands h₀
  apply A.near_of_eventually
  filter_upwards [A.plot.eventually_of_near (V.openPatch i _ h₀), hf] with t ht h
  rw [A.center] at h
  have hb := V.polarized i _ ht
  have hc := V.polarized i x hi
  exact ⟨ht, torusOperator_eq_of_pieces_eq _ _ _ _ _ hb.basis hc.basis (hb.piece_eq_of_step_eq hc h)⟩

theorem compatible_of_period_zero (x y : X) :
    ∃ P : MTQuotient r r, P.Compatible V.weight V.label (V.H x x) V.label (V.H y y) := by
  let R := fun u v => ∃ P : MTQuotient r r, P.Compatible V.weight V.label (V.H u u) V.label (V.H v v)
  have ht {a b c} (h : R a b) (k : R b c) : R a c := by
    obtain ⟨P, hP⟩ := h
    obtain ⟨Q, hQ⟩ := k
    exact ⟨_, hQ.comp hP⟩
  have hl (u) : M.Near u (fun v => R u v ∧ R v u) := by
    apply (V.near_torusOperator_eq_of_period_zero hs hp (V.covers u)).mono
    rintro v ⟨hv, he⟩
    have h := (near_chartQuotient_transition (V.covers v) hv).self.2.2
    have k := (near_chartQuotient_transition hv (V.covers v)).self.2.2
    exact ⟨⟨_, fun z hz => by rw [← he z]; exact h z hz⟩, ⟨_, fun z hz => by rw [← he z]; exact k z hz⟩⟩
  letI := M.pathConnected_points
  have hc : IsLocallyConstant (fun u : M.Points => R x (M.value u)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun u => ?_
    exact (M.eventually_point_iff (M.value u) _).mpr ((hl _).mono fun _ h =>
      propext ⟨fun hv => ht hv h.2, fun hu => ht hu h.1⟩)
  exact (hc.apply_eq_of_preconnectedSpace (M.point x) (M.point y)).mp
    ⟨MTQuotient.identity _, MTQuotient.identity_compatible _ _ _⟩

end Variation

namespace WeightedVariation

variable {w : ℤ} (V C : WeightedVariation M w)

theorem freeze_quotient_of_period_zero (hs : M.Smooth) (hp : C.V.data.p (whole X) = 0) (z : X) :
    (C.freeze z).V.LocalHodgeQuotient C.V := by
  refine ⟨rfl, fun x => ?_⟩
  obtain ⟨P, hP⟩ := C.V.compatible_of_period_zero hs hp z x
  refine ⟨x, x, P, (C.V.near_torusOperator_eq_of_period_zero hs hp (C.V.covers x)).mono ?_⟩
  rintro y ⟨hy, he⟩
  refine ⟨C.V.covers z, hy, ?_⟩
  change P.Compatible C.V.weight C.V.label (C.V.H z z) C.V.label (C.V.H x y)
  intro t ht
  rw [he t, hP t ht]

theorem quotient_freeze_of_period_zero (hs : M.Smooth) (hp : C.V.data.p (whole X) = 0) (z : X) :
    C.V.LocalHodgeQuotient (C.freeze z).V := by
  refine ⟨rfl, fun x => ?_⟩
  obtain ⟨P, hP⟩ := C.V.compatible_of_period_zero hs hp x z
  refine ⟨x, x, P, (C.V.near_torusOperator_eq_of_period_zero hs hp (C.V.covers x)).mono ?_⟩
  rintro y ⟨hy, he⟩
  refine ⟨hy, C.V.covers z, ?_⟩
  change P.Compatible C.V.weight C.V.label (C.V.H x y) C.V.label (C.V.H z z)
  intro t ht
  rw [he t, hP t ht]

theorem finiteOptima_plus_of_period_zero (hs : M.Smooth) (hp : C.V.data.p (whole X) = 0)
    (z : X) {k : ℕ} (hk : C.V.dimPointLie z ≤ k)
    (hf : ∀ L : List X, L.length = k → (V.withFrozen L).V.FiniteOptima) : (V.plus C).V.FiniteOptima := by
  have h := V.finiteOptima_plus_at_order (C.freeze z) hs z (fun _ => rfl) hk hf
  exact h.quotient hs (quotient_plus (Variation.LocalHodgeQuotient.refl V.V)
    (C.freeze_quotient_of_period_zero hs hp z))

end WeightedVariation
end ZilberPink.Coordinates
