import ZilberPink.MAFinite
import ZilberPink.MAOrbit

/-!
# A criterion for fixed subsystems

On a smooth compact base an endomorphism subsystem has
period rank zero precisely when it centralizes the Lie
algebra of algebraic monodromy. The forward implication
and the equivalent finite monodromy test do not require
compactness.
-/

namespace ZilberPink.Coordinates.Variation.Subsystem

open Set EndHodge

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {E : IntegralEmbedding (r * r) s} {U : Submodule ℂ (Mat r)}
    (D : V.endomorphisms.Subsystem E) (hE : E.space = subspace U)

include hE

theorem finite_orbits_of_finite_monodromy (h : (D.variation.monodromyGroup z : Set (RationalChange s)).Finite)
    {T : Mat r} (hT : T ∈ U) : ((fun A : Mat r => A * T * A⁻¹) '' V.algebraicMonodromy z).Finite := by
  let S := RationalChange.l '' (V.monodromyGroup z : Set (RationalChange r))
  let F := fun A : Mat r => A * T * A⁻¹
  have hd : ∀ A ∈ S, A.det ≠ 0 := by
    rintro _ ⟨e, _, rfl⟩
    exact e.det_left_ne_zero
  have hr (i j) : FrameRegular (fun A => F A i j) :=
    FrameRegular.sum Finset.univ fun k => (FrameRegular.sum Finset.univ fun l =>
      (FrameRegular.entry i l).mul (FrameRegular.const (T l k))).mul (FrameRegular.inv_entry k j)
  have hv : pack T ∈ E.space := by rw [hE, mem_subspace, unpack_pack]; exact hT
  have hf : (F '' S).Finite := by
    apply (h.image (fun e => unpack (E.A.mulVec (e.l.mulVec (E.L.mulVec (pack T)))))).subset
    rintro _ ⟨_, ⟨_, ⟨γ, rfl⟩, rfl⟩, rfl⟩
    refine ⟨D.variation.transportChange γ, ⟨γ, rfl⟩, ?_⟩
    have he := D.end_transport γ (E.L.mulVec (pack T))
    rw [E.project hv, unpack_pack] at he
    change _ = (V.transportChange γ).l * T * (V.transportChange γ).l⁻¹
    rw [Matrix.inv_eq_right_inv (V.transportChange γ).lv]
    exact he
  change (F '' frameClosure S).Finite
  rwa [image_frameClosure_of_finite hd hr hf]

theorem finite_monodromy_iff_commute : (D.variation.monodromyGroup z : Set (RationalChange s)).Finite ↔
    ∀ A ∈ lie (V.algebraicMonodromy z), ∀ T ∈ U, Commute A T := by
  have hG := V.rational_algebraicMonodromy z
  constructor
  · intro h A ha T ht
    exact hG.finite_conjugate_orbit_iff.mp (D.finite_orbits_of_finite_monodromy hE h ht) A ha
  · intro h
    exact D.finite_monodromy_of_finite_orbits hE (fun T ht => hG.finite_conjugate_orbit (fun A ha => h A ha T ht))

variable [IrreducibleSpace X] {hs : M.Smooth} (P : (V.based hs z).endomorphisms.Subsystem E)

theorem based_finite_monodromy_iff_commute : (P.variation.monodromyGroup z : Set (RationalChange s)).Finite ↔
    ∀ A ∈ lie (V.algebraicMonodromy z), ∀ T ∈ U, Commute A T := by
  simpa only [based_algebraicMonodromy] using P.finite_monodromy_iff_commute (z := z) hE

theorem commute_of_period_zero (h : P.variation.data.p (whole X) = 0) :
    ∀ A ∈ lie (V.algebraicMonodromy z), ∀ T ∈ U, Commute A T :=
  (P.based_finite_monodromy_iff_commute hE).mp (P.variation.finite_monodromy_of_period_zero hs h z)

theorem period_zero_iff_commute (hk : M.ClassicallyCompact) : P.variation.data.p (whole X) = 0 ↔
    ∀ A ∈ lie (V.algebraicMonodromy z), ∀ T ∈ U, Commute A T :=
  (P.variation.period_zero_iff_finite_monodromy hs hk z).trans (P.based_finite_monodromy_iff_commute hE)

end ZilberPink.Coordinates.Variation.Subsystem
