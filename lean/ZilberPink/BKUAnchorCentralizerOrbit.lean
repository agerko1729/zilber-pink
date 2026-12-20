import ZilberPink.MJCenter
import ZilberPink.AAFEnd
import ZilberPink.MAOrbit
import ZilberPink.GradingLieNormalizer

/-!
# The finite-orbit endomorphisms

Commutation with the Lie algebra of algebraic monodromy is
equivalent to finiteness of the orbit under actual loops.
The loop group itself need not be connected or finite.
-/

namespace ZilberPink.Coordinates.Variation

open Set EndHodge

variable {X : Type} [TopologicalSpace X] {r n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) (z : X)

theorem mem_monodromyCentralizer_iff (T : Mat r) :
    T ∈ V.monodromyCentralizer z ↔ V.endomorphisms.FiniteMonodromyOrbit z (pack T) := by
  let G := V.algebraicMonodromy z
  let S := RationalChange.l '' (V.monodromyGroup z : Set (RationalChange r))
  let F := fun A : Mat r => A * T * A⁻¹
  let K := (fun e : RationalChange (r*r) => e.l.mulVec (pack T)) ''
    (V.endomorphisms.monodromyGroup z : Set (RationalChange (r*r)))
  have he (γ : Path (M.point z) (M.point z)) :
      unpack ((V.endomorphisms.transportChange γ).l.mulVec (pack T)) = F (V.transportChange γ).l := by
    rw [V.end_transport, action, unpack_mulVec, unpack_pack]
  constructor
  · intro h
    have hf : (F '' G).Finite := (V.rational_algebraicMonodromy z).finite_conjugate_orbit h
    refine (hf.image pack).subset ?_
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, mem_matrixClosure _ ⟨γ, rfl⟩, rfl⟩, (congrArg pack (he γ).symm).trans (pack_unpack _)⟩
  intro h
  have hf : (F '' S).Finite := by
    refine ((show K.Finite from h).image unpack).subset ?_
    rintro _ ⟨_, ⟨_, ⟨γ, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨γ, rfl⟩, rfl⟩, he γ⟩
  have hd : ∀ A ∈ S, A.det ≠ 0 := by rintro _ ⟨e, _, rfl⟩; exact e.det_left_ne_zero
  have hr (i j) : FrameRegular (fun A => F A i j) :=
    FrameRegular.sum Finset.univ fun k => (FrameRegular.sum Finset.univ fun l =>
      (FrameRegular.entry i l).mul (FrameRegular.const (T l k))).mul (FrameRegular.inv_entry k j)
  apply (V.rational_algebraicMonodromy z).finite_conjugate_orbit_iff.mp
  change (F '' frameClosure S).Finite
  rwa [image_frameClosure_of_finite hd hr hf]

theorem rational_monodromyCentralizer : RationalSpace (V.monodromyCentralizer z) := by
  intro σ T hT A hA
  have hh := (hT _ ((V.rational_algebraicMonodromy z).map_mem_lie σ.symm hA)).eq
  have he := congrArg (fun B : Mat r => B.map σ) hh
  have ha : (A.map σ.symm).map σ = A := by ext; simp
  change A * T.map σ = T.map σ * A
  simpa only [Matrix.map_mul, ha] using he

end ZilberPink.Coordinates.Variation
