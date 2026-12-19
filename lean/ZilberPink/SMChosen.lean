import ZilberPink.SMTransport
import ZilberPink.DomainSlice

/-!
# Flags on a constant endomorphism subsystem at a chosen level

The level normalizes the generic group and preserves the
subsystem. A flag over the period image then admits a
splitting whose induced flag is integrally identified with
the one at any selected base point.
-/

namespace ZilberPink.Coordinates.Variation

open EndHodge Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r s : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) {z : X}
    {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

@[simp] theorem based_Q (z x : X) : (V.based hs z).Q x = V.Q z := by
  change (1 : RationalChange r).pushPairing (V.Q z) = _
  have h : (1 : RationalChange r).reverse.rationalLeft = 1 := by
    have he : (1 : RationalChange r).reverse.rationalLeft.map (algebraMap ℚ ℂ) =
        (1 : Matrix (Fin r) (Fin r) ℚ).map (algebraMap ℚ ℂ) := by
      rw [RationalChange.map_rationalLeft]
      change 1 = _
      simp
    exact Matrix.ext fun i j => Rat.cast_injective (congrFun (congrFun he i) j)
  simp only [RationalChange.pushPairing, h, Matrix.transpose_one, one_mul, mul_one]

theorem based_polarized (z x : X) : Polarized V.weight V.label (V.Q z) ((V.based hs z).H x x) := by
  have h := (V.based hs z).polarized _ _ ((V.based hs z).covers x)
  rw [V.based_Q] at h
  exact h

theorem based_group_rank_le (z x : X) :
    Filtered.rank (parabolicSpace V.label ((V.based hs z).H x x))
      (lieSpace (V.rational_genericGroup hs z)) ≤ V.data.a (whole X) := by
  obtain ⟨_,T,hT,he⟩ := V.based_in_orbit hs z ((V.based hs z).covers x)
  have hG := V.rational_genericGroup hs z
  rw [parabolicSpace_eq_of_step_eq he, hG.rank_mul _ (V.polarized _ _ (V.covers z)).basis
    (realIdentityGroup_subset hT)]
  obtain ⟨A⟩ := hs.2.exists_local_plot z
  obtain ⟨y,hy,_,hi,hgerm,_,hr,_⟩ := V.local_control (Y := whole X) A (V.covers z)
    (V.openPatch z z (V.covers z))
  have h := Filtered.rank_mono (parabolicSpace V.label (V.H z z))
    (lieSpace_mono hG (V.markedGroup_rational hi) (V.genericGroup_subset_of_germ hs hgerm))
  exact h.trans (hr.le.trans ((V.domain_isGreatest (whole X)).2 ⟨y,hy,rfl⟩))

theorem chosenPeriodMap_eq_based (x : X) :
    V.chosenPeriodMap hΓ x = flagClass V.label Γ
      ⟨(V.based hs z).H x x, (V.based_polarized hs z x).basis⟩ := by
  obtain ⟨γ,hγ⟩ := V.exists_referenceTransport z x
  rw [V.chosenPeriodMap_eq_class hΓ γ]
  apply congrArg (flagClass V.label Γ)
  apply Subtype.ext
  change (V.transportChange γ).l * V.H x x = (V.based hs z).H x x
  rw [V.based_H, hγ]

namespace Subsystem

variable {V hs} {E : IntegralEmbedding (r*r) s} (D : (V.based hs z).endomorphisms.Subsystem E)

theorem based_fixed_transport (hp : D.variation.data.p (whole X) = 0) (x y : X) :
    (integralFlagTransports D.label (E.form (form (V.Q z))) (E.form (form (V.Q z)))
      (D.H x x) (D.H y y)).Nonempty := by
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point y)
  have hq (t : X) : D.variation.Q t = E.form (form (V.Q z)) := by
    change E.form (form ((V.based hs z).Q t)) = _
    rw [V.based_Q]
  refine ⟨D.variation.transportChange γ, D.variation.transportChange_integral γ, ?_, fun p => ?_⟩
  · simpa only [hq] using D.variation.transportChange_isometry γ
  exact (D.variation.step_transportedFrame γ p).symm.trans
    (D.variation.step_transported_eq_of_period_zero hs hp γ p)

theorem exists_fixed_splitting (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
    (hE : ∀ e ∈ Γ, MapsTo (action e.l).mulVec E.space E.space)
    (hp : D.variation.data.p (whole X) = 0) (x : X)
    {T : Mat r} (hT : T ∈ V.chosenImage hΓ (whole X)) :
    ∃ (H : Mat r) (F : Mat s), Polarized V.weight V.label (V.Q z) H ∧
      hodgeTorus V.weight V.label H ⊆ V.genericGroup z ∧ (∀ p, step V.label T p = step V.label H p) ∧
      F.det ≠ 0 ∧ E.Compatible (EndHodge.label V.label) (action H) D.label F ∧
      (integralFlagTransports D.label (E.form (form (V.Q z))) (E.form (form (V.Q z))) (D.H x x) F).Nonempty := by
  obtain ⟨A, ⟨y,_,hy⟩,rfl⟩ := hT
  rw [V.chosenPeriodMap_eq_based hs hΓ y, flagClass_eq_iff] at hy
  obtain ⟨e,he,het⟩ := hy
  let B := (V.based hs z).H y y
  have hB := V.based_polarized hs z y
  have hi := (V.based hs z).covers y
  obtain ⟨F,hF,hc,hf⟩ := E.exists_induced_flag e (hI e he) (hE e he) (hQ e he) hB (D.basis _ _ hi)
    (D.compatible _ _ hi)
  refine ⟨e.l * B, F, hB.of_rational_isometry hB e (hQ e he), (torus_le_pointGroup _ _ _).trans ?_,
    fun p => (het p).trans (columnSpace_mul _ _ _).symm, hF,hc,
    integralFlagTransports_nonempty_trans (D.based_fixed_transport hp x y) hf⟩
  have hg : e.act '' (V.based hs z).markedGroup y y = pointGroup V.weight V.label (e.l * B) :=
    e.pointGroup_eq fun _ => (columnSpace_mul _ _ _).symm
  rw [← hg]
  rintro _ ⟨t,ht,rfl⟩
  exact hN e he (V.based_markedGroup hs z y ht)

end Subsystem
end ZilberPink.Coordinates.Variation
