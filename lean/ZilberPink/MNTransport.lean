import ZilberPink.MNMonodromy
import ZilberPink.MUFlat

/-!
# Rational isomorphism of the local systems

An intertwiner at a reference point transports to all fibers
independently of the paths. In overlapping local markings the
transported isomorphism is locally constant.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V W : Variation M r) (z : X)

/-- A fiberwise rational isomorphism intertwining all paths
and locally constant in the markings of the two atlases. -/
structure RationalTransportIso where
  change : X → RationalChange r
  path : ∀ {x y : X} (γ : Path (M.point x) (M.point y)),
    change y * V.transportChange γ = W.transportChange γ * change x
  flat : ∀ x, M.Near x fun y => ∃ (hv : y ∈ V.patch x) (hw : y ∈ W.patch x),
    change y * V.transition (V.covers y) hv = W.transition (W.covers y) hw * change x

theorem exists_rationalTransportIso (hs : M.Smooth) (e : RationalChange r)
    (h : ∀ γ : Path (M.point z) (M.point z), e.l * (V.transportChange γ).l = (W.transportChange γ).l * e.l) :
    ∃ J : V.RationalTransportIso W, J.change z = e := by
  haveI := hs.2.locPathConnected_points
  obtain ⟨J, ⟨h₀, hj⟩, _⟩ := existsUnique_flatIdentification h
  refine ⟨⟨J, fun γ => hj _ _ γ, fun x => ?_⟩, h₀⟩
  let U := (M.value ⁻¹' V.patch x) ∩ (M.value ⁻¹' W.patch x)
  have ho : IsOpen U :=
    ((M.isOpen_points_iff _).mpr (V.openPatch x)).inter ((M.isOpen_points_iff _).mpr (W.openPatch x))
  have hu := (M.isOpen_points_iff _).mp (ho.pathComponentIn (M.point x)) x
    (JoinedIn.refl (show M.point x ∈ U from ⟨V.covers x, W.covers x⟩))
  refine hu.mono fun y hy => ?_
  have hy' : M.point y ∈ U := JoinedIn.target_mem hy
  obtain ⟨γ, hγ⟩ := hy
  refine ⟨hy'.1, hy'.2, ?_⟩
  have ht := hj x y γ
  rw [V.transportChange_in γ (fun t => (hγ t).1) (V.covers x) hy'.1,
    W.transportChange_in γ (fun t => (hγ t).2) (W.covers x) hy'.2] at ht
  change J y * (V.transition (V.covers y) hy'.1 * V.transition (V.covers x) (V.covers x)) =
    (W.transition (W.covers y) hy'.2 * W.transition (W.covers x) (W.covers x)) * J x at ht
  simpa only [transition_self, mul_one] using ht

/-- The character determines the rational local system of
a variation on a smooth irreducible base. -/
theorem loop_trace_iff_rationalTransportIso (hs : M.Smooth) :
    (∀ γ : Path (M.point z) (M.point z), (V.transportChange γ).l.trace = (W.transportChange γ).l.trace) ↔
      Nonempty (V.RationalTransportIso W) := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := V.exists_rationalChange_of_loop_trace W z hs h
    obtain ⟨J, _⟩ := V.exists_rationalTransportIso W z hs e he
    exact ⟨J⟩
  · rintro ⟨J⟩ γ
    let e := J.change z
    have he : e.l * (V.transportChange γ).l = (W.transportChange γ).l * e.l :=
      congrArg RationalChange.l (J.path γ)
    calc
      _ = (e.v * (e.l * (V.transportChange γ).l)).trace := by rw [← mul_assoc, e.vl, one_mul]
      _ = (W.transportChange γ).l.trace := by rw [he, Matrix.trace_mul_comm, mul_assoc, e.lv, mul_one]

/-- In weight zero with full monodromy Lie algebras, equality of
characters identifies the Hodge splittings in every fiber. -/
theorem exists_hodgeIdentification_of_loop_trace (hs : M.Smooth)
    (hv : V.weight = 0) (hw : W.weight = 0) (hV : V.FullMonodromyLie hs z) (hW : W.FullMonodromyLie hs z)
    (h : ∀ γ : Path (M.point z) (M.point z), (V.transportChange γ).l.trace = (W.transportChange γ).l.trace) :
    ∃ J : V.RationalTransportIso W, ∀ (x : X) (p : ℤ),
      (J.change x).l.mulVec '' piece V.label (V.H x x) p = piece W.label (W.H x x) p := by
  obtain ⟨J⟩ := (V.loop_trace_iff_rationalTransportIso W z hs).mp h
  have hj : V.FlatIdentification W J.change := fun _ _ γ => J.path γ
  exact ⟨J, hj.piece_image hv hw hV hW⟩

end ZilberPink.Coordinates.Variation
