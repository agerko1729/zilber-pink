import ZilberPink.SMSmall
import ZilberPink.MJCenter
import ZilberPink.MJPerfect
import ZilberPink.FFStationary
import ZilberPink.IntegralPresentation

/-!
# Transporting a stationary adjoint space to another lattice

Move the complex space by the rational change of reference and
take its saturated integral lattice in the new coordinates.
The torus restrictions remain stationary.
-/

/-!
## The fixed Lie summand under a level change

For any monodromy splitting the fixed summand is exactly
the centralizer of the monodromy Lie algebra in the generic
Lie algebra. A group normalizing both preserves this space.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open EndHodge Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) {Γ : Subgroup (RationalChange r)}

theorem mem_fixed_iff (T : Mat r) :
    pack T ∈ D.F.space ↔ T ∈ lie (V.genericGroup z) ∧ T ∈ V.monodromyCentralizer z := by
  constructor
  · intro h
    exact ⟨(pack_mem_lieSubspace _).mp ((le_sup_right.trans D.full.le) h), fun _ ha => D.commute ha h⟩
  rintro ⟨ht,hc⟩
  obtain ⟨A,ha,B,hb,rfl⟩ := D.decompose ht
  have hA : A ∈ V.monodromyCentralizer z := by
    rw [← add_sub_cancel_right A B]
    exact (V.monodromyCentralizer z).sub_mem hc (fun _ hx => D.commute hx hb)
  have hz : A = 0 := by
    apply V.eq_zero_of_central_derived z hs (V.lie_algebraicMonodromy_le_derivedSpan hs z ha)
    intro T hT
    obtain ⟨E,he,hE⟩ := D.actions_eq T hT
    simpa only [sub_add_cancel] using (hE A ha).add_left (hA E he)
  rw [hz, zero_add]
  exact hb

theorem preserves_fixed (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
    (hM : ∀ e ∈ Γ, MapsTo e.act (lie (V.algebraicMonodromy z)) (lie (V.algebraicMonodromy z))) :
    ∀ e ∈ Γ, MapsTo (action e.l).mulVec D.F.space D.F.space := by
  intro e he v hv
  let T := unpack v
  have hT : pack T ∈ D.F.space := by rwa [pack_unpack]
  obtain ⟨ht,hc⟩ := (D.mem_fixed_iff T).mp hT
  have h : (action e.l).mulVec v = pack (e.act T) := by
    rw [← pack_unpack ((action e.l).mulVec v), action, unpack_mulVec, Matrix.inv_eq_right_inv e.lv]
    rfl
  rw [h]
  apply (D.mem_fixed_iff _).mpr
  refine ⟨e.maps_lie (hN e he) ht, fun A ha => ?_⟩
  have h' := congrArg e.act (hc (e.reverse.act A) (hM e⁻¹ (Γ.inv_mem he) ha)).eq
  simpa only [RationalChange.act_mul, RationalChange.act_reverse] using h'

include D in
theorem preserves_monodromy_of_mem_generic {e : RationalChange r} (he : e.l ∈ V.genericGroup z) :
    MapsTo e.act (lie (V.algebraicMonodromy z)) (lie (V.algebraicMonodromy z)) := by
  have h := D.moving.based_genericGroup_le_normalizer D.monodromy he
  intro T hT
  have ht := h.2 T hT
  rwa [Matrix.inv_eq_right_inv e.lv] at ht

end ZilberPink.Coordinates.Variation.MonodromySplit

/-!
## Empty atypical classes for a monodromy splitting with small moving orbit

The level preserves the generic group and the monodromy Lie
algebra. The image need not be closed. The singularity test
uses the closure but only attained period values enter the
second class.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
    (hM : ∀ e ∈ Γ, MapsTo e.act (lie (V.algebraicMonodromy z)) (lie (V.algebraicMonodromy z)))

theorem increment_le_moving (Y : Subvariety X) :
    V.data.a Y - D.fixed.variation.data.a Y ≤ D.moving.variation.data.a Y := by
  rw [← D.orbit]
  exact sub_le_iff_le_add.mpr (D.moving.variation.directSum_domain_le D.fixed.variation rfl Y)

include hQ hI hN hM in
theorem hodgeSingular_preimage_empty (ha : D.moving.variation.data.a (whole X) ≤ 1) :
    V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ = ∅ :=
  D.fixed.hodgeSingular_preimage_empty_of_increment hΓ hQ hI hN (D.preserves_fixed hN hM) D.zero
    ((D.increment_le_moving _).trans ha)

include hQ hI hN hM in
theorem hodgeConclusion (ha : D.moving.variation.data.a (whole X) ≤ 1) :
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.hodgeSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  V.chosen_empty_of_tests hΓ hs (D.hodgeSingular_preimage_empty hΓ hQ hI hN hM ha)
    (V.imageNumerical_empty_of_spread hs (D.spread ha) z)

theorem hodgeConclusion_monodromy (ha : D.moving.variation.data.a (whole X) ≤ 1) :
    let hΓ : V.monodromyGroup z ≤ V.monodromyGroup z := le_rfl
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.hodgeSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ) := by
  refine D.hodgeConclusion le_rfl ?_ ?_ (V.monodromy_maps_genericGroup z) ?_ ha
  · rintro _ ⟨γ, rfl⟩
    exact V.transportChange_isometry γ
  · rintro _ ⟨γ, rfl⟩
    exact V.transportChange_integral γ
  rintro _ ⟨γ, rfl⟩
  exact (V.transportChange γ).maps_lie (V.transport_maps_algebraicMonodromy γ)

end ZilberPink.Coordinates.Variation.MonodromySplit

/-! ## The adjoint space after a lattice change -/

namespace ZilberPink.Coordinates.Variation.ReferenceLattice

open EndHodge Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r s : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (K : V.ReferenceLattice z) {Γ : Subgroup (RationalChange r)}
    {E : IntegralEmbedding (r*r) s} (D : (V.based hs z).endomorphisms.Subsystem E)

theorem based_frame (hs : M.Smooth) (i x : X) :
    ((K.variation hs).based hs z).H i x = K.e.l * (V.based hs z).H i x := by
  let W := K.variation hs
  have h : W.referenceTransport z i = 1 := by
    by_cases hi : i = z
    · rw [hi, W.referenceTransport_self]
    letI := M.pathConnected_points
    let γ := PathConnectedSpace.somePath (M.point i) (M.point z)
    have he : V.transportChange γ = V.referenceTransport z i := by simp [referenceTransport, hi, γ]
    have hw : W.referenceTransport z i = W.transportChange γ := by simp [referenceTransport, hi, γ]
    rw [hw, K.transportChange hs γ, K.marking_self, he, ← marking, mul_inv_cancel]
  rw [based_H, h, RationalChange.one_l, one_mul, based_H, ← mul_assoc]
  rfl

theorem based_end_torus (hs : M.Smooth) (i x : X) (t : ℂ) :
    torusOperator 0 (EndHodge.label V.label) (action (((K.variation hs).based hs z).H i x)) t * action K.e.l =
      action K.e.l * torusOperator 0 (EndHodge.label V.label) (action ((V.based hs z).H i x)) t := by
  have h := isUnit_iff_ne_zero.mpr (action_det_ne K.e.det_left_ne_zero)
  rw [K.based_frame, action_mul]
  simp only [torusOperator, Matrix.mul_inv_rev, mul_assoc, Matrix.nonsing_inv_mul _ h, mul_one]

omit [IrreducibleSpace X] in
theorem maps_adjoint_image (hE : ∀ e ∈ Γ, MapsTo (action e.l).mulVec E.space E.space) :
    ∀ e ∈ K.e.conjugateGroup Γ, MapsTo (action e.l).mulVec (E.space.map (action K.e.l).mulVecLin)
      (E.space.map (action K.e.l).mulVecLin) := by
  rintro _ ⟨t,ht,rfl⟩ _ ⟨v,hv,rfl⟩
  refine ⟨(action t.l).mulVec v, hE t ht hv, ?_⟩
  change (action K.e.l).mulVec ((action t.l).mulVec v) =
    (action (K.e * t * K.e⁻¹).l).mulVec ((action K.e.l).mulVec v)
  simp only [Matrix.mulVec_mulVec, ← action_mul, ← RationalChange.mul_l, inv_mul_cancel_right]

omit [IrreducibleSpace X] in
private theorem rational_adj (σ : ℂ ≃+* ℂ) : (action K.e.l).map σ = action K.e.l := by
  have h : K.e.l.map σ = K.e.l := (MTQuotient.ofChange K.e).rational_q σ
  rw [← action_map σ K.e.det_left_ne_zero, h]

theorem adjoint_fixedSpaceConditions (hΓ : V.monodromyGroup z ≤ Γ)
    (hE : ∀ e ∈ Γ, MapsTo (action e.l).mulVec E.space E.space)
    (hp : D.variation.data.p (whole X) = 0) :
    ((K.variation hs).based hs z).endomorphisms.FixedSpaceConditions (E.space.map (action K.e.l).mulVecLin) := by
  let W := K.variation hs
  let A := (V.based hs z).endomorphisms
  let B := (W.based hs z).endomorphisms
  let L := action K.e.l
  let U := E.space.map L.mulVecLin
  have h := D.fixedSpaceConditions hs hp
  have hi {i x : X} (hx : x ∈ B.patch i) : x ∈ A.patch i := W.connectedPatch_subset i hx
  have he (i x : X) (t : ℂ) (v : Vec (r*r)) :
      (torusOperator 0 B.label (B.H i x) t).mulVec (L.mulVec v) =
        L.mulVec ((torusOperator 0 A.label (A.H i x) t).mulVec v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (fun T : Mat (r*r) => T.mulVec v) (K.based_end_torus hs i x t)
  change B.FixedSpaceConditions U
  constructor
  · rintro σ _ ⟨v,hv,rfl⟩
    refine ⟨σ ∘ v, h.rational σ _ hv, funext fun i => ?_⟩
    have he : σ (L.mulVec v i) = (L.map σ).mulVec (σ ∘ v) i := σ.toRingHom.map_mulVec L v i
    rw [show L.map σ = L from K.rational_adj σ] at he
    exact he.symm
  · intro i j x h₁ h₂
    have h₁' : x ∈ (W.based hs z).patch i := h₁
    have h₂' : x ∈ (W.based hs z).patch j := h₂
    have hm := K.monodromyGroup_le hs hΓ (W.based_transition hs z h₁' h₂')
    rw [show (B.transition h₁ h₂).l = action ((W.based hs z).transition h₁' h₂').l from
      (W.based hs z).endomorphism_change h₁' h₂']
    exact K.maps_adjoint_image hE _ hm
  · rintro i x hx t ht _ ⟨v,hv,rfl⟩
    exact ⟨_, h.torus i x (hi hx) t ht hv, (he i x t v).symm⟩
  intro i x hx
  apply (h.local_eq i x (hi hx)).mono
  rintro y hy t ht _ ⟨v,hv,rfl⟩
  exact (he i y t v).trans ((congrArg L.mulVec (hy t ht v hv)).trans (he i x t v).symm)

theorem adjoint_subobject {t : ℕ} {F : IntegralEmbedding (r*r) t}
    (B : ((K.variation hs).based hs z).endomorphisms.Subsystem F)
    (hF : E.space.map (action K.e.l).mulVecLin ≤ F.space) :
    B.variation.LocalHodgeSubobject D.variation := by
  let L := action K.e.l
  let T := F.L * L * E.A
  have he : F.A * T = L * E.A := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec, show T = F.L * (L * E.A) from Matrix.mul_assoc _ _ _,
      ← Matrix.mulVec_mulVec]
    apply F.project
    rw [← Matrix.mulVec_mulVec]
    exact hF ⟨_, E.mem_space v, rfl⟩
  have hi : Function.Injective T.mulVec := by
    intro v u h
    have hm := congrArg F.A.mulVec h
    simp only [Matrix.mulVec_mulVec, he] at hm
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hm
    have hL := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det L).mpr
      (isUnit_iff_ne_zero.mpr (action_det_ne K.e.det_left_ne_zero)))
    exact E.injective (hL hm)
  have hr (σ : ℂ ≃+* ℂ) : T.map σ = T := by
    have hh : F.L.map σ = F.L := by ext; simp [IntegralEmbedding.L]
    simp only [T, Matrix.map_mul, hh, L, K.rational_adj, E.rational_A]
  refine ⟨rfl, fun i => ⟨i,i,T,hr,hi,(B.variation.openPatch i i (B.variation.covers i)).mono ?_⟩⟩
  intro x hx
  have hj : x ∈ D.variation.patch i := (K.variation hs).connectedPatch_subset i hx
  refine ⟨hx,hj,fun t ht => ?_⟩
  let U := torusOperator 0 D.label (D.H i x) t
  let U' := torusOperator 0 B.label (B.H i x) t
  let R := torusOperator 0 (EndHodge.label V.label) (action ((V.based hs z).H i x)) t
  let R' := torusOperator 0 (EndHodge.label V.label) (action (((K.variation hs).based hs z).H i x)) t
  have hu : E.A * U = R * E.A := D.compatible i x hj t ht
  have hu' : F.A * U' = R' * F.A := B.compatible i x hx t ht
  have h : F.A * (T * U) = F.A * (U' * T) := by
    rw [← Matrix.mul_assoc F.A T, he, Matrix.mul_assoc, hu, ← Matrix.mul_assoc L,
      ← show R' * L = L * R from K.based_end_torus hs i x t, Matrix.mul_assoc, ← he,
      ← Matrix.mul_assoc, ← hu', Matrix.mul_assoc]
  change T * U = U' * T
  simpa only [← Matrix.mul_assoc, F.LA, Matrix.one_mul] using congrArg (fun A => F.L * A) h

end ZilberPink.Coordinates.Variation.ReferenceLattice
