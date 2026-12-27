import ZilberPink.Isolation.RetainedLoss
import ZilberPink.BKUAnchorStrata
import ZilberPink.BKUAnchorSimple
import ZilberPink.Isolation.AlgebraicMatches

/-!
# Arithmetic envelopes of moving matches

On a base stable over the algebraic numbers the separate matching
member gives an absolute bound. The gain of the point for the list
is at most the sum of its individual gains. In particular, a new
dependence between losing factors creates no further gain under
the strict contraction tests.
-/

namespace ZilberPink.Coordinates.SeparateFactors
open Set Classical WeightedVariation OwnEnvelope ModelObj OrbitLoss JointCentralizer
open private Variation.empty_orbit from ZilberPink.Geometric.Factors
noncomputable section
variable {B : ModelObj} (hb : B.M.StableOverAlgebraics)
    {H K : Finset (WeightedVariation B.M 0)} {Y : Subvariety B.X} {z x : B.X}
local notation "E" => whole B.X

private theorem gain_list (L : List (WeightedVariation B.M 0)) (T : Subvariety B.X) :
    (sum L).V.envelopeGain hb T ≤ (L.map (remainder hb T)).sum := by
  induction L with
  | nil =>
    change (empty B.M 0).V.data.a (hb.envelope T) - (empty B.M 0).V.data.a T ≤ 0
    rw [Variation.empty_orbit, Variation.empty_orbit, sub_self]
  | cons U L ih =>
    have h := gain_cons_le hb T U L
    unfold gain at h
    rw [List.map_cons, List.sum_cons]
    omega

private theorem gain_diagonal (K : Finset (WeightedVariation B.M 0))
    (U : WeightedVariation (Space B K).M 0) (x : B.X) :
    (pullback (diagonal_regular B K.card) U).V.envelopeGain hb (point x) =
      U.V.envelopeGain (B := Space B K) (origin.power_stable B origin_stable hb K.card)
        (point (diagonal B K.card x)) := by
  let h := diagonal_regular B K.card
  have hi : h.imageClosure (point x) = point (diagonal B K.card x) := by
    apply SetLike.coe_injective
    change closure (diagonal B K.card '' {x}) = {diagonal B K.card x}
    rw [image_singleton, isClosed_singleton.closure_eq]
  exact (U.V.envelopeGain_pullback (B := Space B K) (A := B) _ hb h (diagonal_act hb K.card)
    (point x)).trans (congrArg _ hi)

/-- On the exact moving member, the restricted rank equals the orbit
rank for each summand. Pulling back to the diagonal and comparing
gains at points of full rank translates this to an absolute bound. -/
theorem absolute_gain (ha : Additive (B := B) H)
    (hy : (sum H.toList).V.data.a Y = (sum H.toList).V.data.a E)
    (ht : BoundsOn (B := B) H Y x) (hk : K ⊆ H) (hl : BelowDepth K Y x) :
    (sum K.toList).V.envelopeGain hb (point x) ≤ ∑ U ∈ K, U.V.envelopeGain hb (point x) := by
  let C := Space B K
  let hC : C.M.StableOverAlgebraics := origin.power_stable B origin_stable hb K.card
  let t := diagonal B K.card x
  obtain ⟨Z, _, hz, hr, hm, _⟩ := exact_moving ha hy ht hk hl
  have heq (U : WeightedVariation C.M 0) (h : (joint K).V.LocalHodgeRepresentation U.V) :
      (pullback (diagonal_regular B K.card) U).V.envelopeGain hb (point x) = U.V.envelopeGain (B := C) hC Z :=
    (gain_diagonal hb K U x).trans (U.V.envelopeGain_eq_of_domain_eq (B := C) hC
      (singleton_subset_iff.mpr hz) ((U.V.domain_point t).trans (h.max_of_max C.smooth hz hr)))
  have hh := heq (joint K) (.refl _)
  rw [diagonal_joint] at hh
  rw [hh]
  have hi := gain_list (B := C) hC (K.toList.map (term K)) Z
  rw [List.map_map, Finset.sum_map_toList] at hi
  refine hi.trans_eq (Finset.sum_congr rfl (fun U hu => ?_))
  have hd : pullback (diagonal_regular B K.card) (term K U) = U :=
    pullback_eq_of_comp _ (regular K U) B.M.regular_id U (funext (at_diagonal hu))
  have he := heq (term K U) (projects hu)
  rw [hd] at he
  change remainder (B := C) hC Z (term K U) = _
  rw [he, remainder, represented_moving_on (B := C) (W := joint K) (U := term K U) (projects hu) hm]
  rfl

/-- An exact moving witness forces a proper projected rank at the
arithmetic envelope whenever the point has a strict individual loss. -/
theorem envelope_loss (hf : MovingSimple (B := B) z H) (ha : Additive (B := B) H)
    (hy : (sum H.toList).V.data.a Y = (sum H.toList).V.data.a E)
    (ht : BoundsOn (B := B) H Y x) (hk : K ⊆ H) (hl : BelowDepth K Y x)
    {U : WeightedVariation B.M 0} (hu : U ∈ K) (hu' : U.V.pointOrbitRank x < U.V.data.a E) :
    U.V.data.a (hb.envelope (point x)) < U.V.data.a E := by
  obtain ⟨Z, _, hz, hr, _, hp⟩ := exact_moving ha hy ht hk hl
  let T := (regular K U).imageClosure Z
  have hi : point x ≤ T := singleton_subset_iff.mpr (subset_closure ⟨_, hz, at_diagonal hu x⟩)
  have h₁ : 0 < U.V.data.p T := (hp U hu).trans_eq (U.V.pullback_period (regular K U) B.smooth Z)
  have h₂ : U.V.data.a (point x) = U.V.data.a T := by
    have he := (projects hu).max_of_max (Space B K).smooth hz hr
    change U.V.pointOrbitRank (slot K U (diagonal B K.card x)) = (U.V.pullback (regular K U)).data.a Z at he
    rw [at_diagonal hu, (U.V.pullback_ranks (regular K U) B.smooth Z).2] at he
    exact (U.V.domain_point x).trans he
  rw [U.V.domain_envelope_eq_of_eq hb hi h₂]
  apply lt_of_le_of_ne (U.V.domain_mono (le_whole _))
  intro h₃
  exact hu'.ne ((U.V.domain_point x).symm.trans
    (h₂.trans (U.V.domain_eq_whole_of_simple hb (hf U (hk hu)).1 h₁ h₃)))

/-- Quantitative form using only the original point losses and
adjoint levels. -/
theorem absolute_allowance
    (hf : ∀ U ∈ H, U.V.FullMonodromyLie B.smooth z ∧
      NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (ha : Additive (B := B) H) (hy : (sum H.toList).V.data.a Y = (sum H.toList).V.data.a E)
    (ht : BoundsOn (B := B) H Y x) (hk : K ⊆ H) (hl : BelowDepth K Y x) :
    (sum K.toList).V.envelopeGain hb (point x) ≤ ∑ U ∈ K, allowance B x U := by
  refine (absolute_gain hb ha hy ht hk hl).trans (Finset.sum_le_sum (fun U hu => ?_))
  rw [Variation.envelopeGain, Variation.domain_point]
  by_cases h : U.V.pointOrbitRank x < U.V.data.a E
  · have hm : MovingSimple (B := B) z H := fun T hT => ⟨(hf T hT).2, (hf T hT).1.orbitFromMonodromy⟩
    exact allowance_bound (hf U (hk hu)).1 (hf U (hk hu)).2 (envelope_loss hb hm ha hy ht hk hl hu h)
  exact (sub_nonpos.mpr ((U.V.domain_mono (le_whole _)).trans (le_of_not_gt h))).trans (le_max_left _ _)

/-- One point of an optimum suffices. The bound uses the original
individual losses and levels, with no assumption on a comparison
map or on field degrees. The arithmetic input may differ from Y. -/
theorem optimum_arithmetic
    (hf : ∀ U ∈ H, U.V.FullMonodromyLie B.smooth z ∧
      NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (ha : Additive (B := B) H) (hy : (sum H.toList).V.data.a Y = (sum H.toList).V.data.a E)
    (ht : BoundsOn (B := B) H Y x) (hk : K ⊆ H) (hl : BelowDepth K Y x)
    {A : Set B.X} {Z : Subvariety B.X}
    (hA : Chow.DefinedOverAlgebraics B.M.chow A) (hZ : Z ∈ optima (sum K.toList).V.data.e (inside A))
    (hx : x ∈ (Z : Set B.X))
    (hg : ∑ U ∈ K, allowance B x U ≤ max 1 (sdim (hb.envelope Z) - sdim Z)) :
    Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) := by
  by_contra hn
  obtain ⟨h₁, h₂⟩ := (sum K.toList).V.optimum_point_gain hb hA hZ hn hx
  rw [max_eq_right h₁] at hg
  exact h₂.not_ge ((absolute_allowance hb hf ha hy ht hk hl).trans hg)

end
end ZilberPink.Coordinates.SeparateFactors
