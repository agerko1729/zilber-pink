import ZilberPink.MUFlags

/-!
# A flat rational isomorphism determined by one fiber

An intertwiner of based loops extends uniquely to
an intertwiner of all path transports. For weight-zero
systems with full monodromy Lie algebra it preserves
the Hodge splitting.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V W : Variation M r} {hs : M.Smooth} {z : X} {e : RationalChange r}

/-- Preferred-marking changes compatible with transport along every path. -/
def FlatIdentification (V W : Variation M r) (F : X → RationalChange r) : Prop :=
  ∀ (x y : X) (γ : Path (M.point x) (M.point y)), F y * V.transportChange γ = W.transportChange γ * F x

theorem existsUnique_flatIdentification
    (h : ∀ γ : Path (M.point z) (M.point z), e.l * (V.transportChange γ).l = (W.transportChange γ).l * e.l) :
    ∃! F : X → RationalChange r, F z = e ∧ V.FlatIdentification W F := by
  letI := M.pathConnected_points
  let δ := fun x => PathConnectedSpace.somePath (M.point x) (M.point z)
  let F := fun x => (W.transportChange (δ x))⁻¹ * e * V.transportChange (δ x)
  have he (x : X) (γ : Path (M.point x) (M.point z)) : F x = (W.transportChange γ)⁻¹ * e * V.transportChange γ := by
    have hh : e * V.transportChange ((δ x).symm.trans γ) = W.transportChange ((δ x).symm.trans γ) * e :=
      RationalChange.eq_of_left_eq (h _)
    simp only [transportChange_trans_mul, transportChange_symm] at hh
    simpa only [F, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using
      congrArg (fun a => (W.transportChange γ)⁻¹ * a * V.transportChange (δ x)) hh.symm
  have h₀ : F z = e := by simpa using he z (Path.refl _)
  refine ⟨F, ⟨h₀, fun x y γ => ?_⟩, ?_⟩
  · rw [he x (γ.trans (δ y)), he y (δ y), transportChange_trans_mul, transportChange_trans_mul, mul_inv_rev]
    simp only [mul_assoc, mul_inv_cancel_left]
  rintro G ⟨hG, hh⟩
  funext x
  have ht := hh x z (δ x)
  rw [hG] at ht
  simpa only [F, mul_assoc, inv_mul_cancel_left] using congrArg (fun a => (W.transportChange (δ x))⁻¹ * a) ht.symm

namespace FlatIdentification

variable {F : X → RationalChange r} (h : V.FlatIdentification W F)
    (hv : V.weight = 0) (hw : W.weight = 0) (hV : V.FullMonodromyLie hs z) (hW : W.FullMonodromyLie hs z)

include h hv hw hV hW

theorem piece_image (x : X) (p : ℤ) :
    (F x).l.mulVec '' piece V.label (V.H x x) p = piece W.label (W.H x x) p := by
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let a := V.transportChange γ
  let b := W.transportChange γ
  have hi := (moving_hodge_uniqueness hv hw hV hW (F z).det_left_ne_zero
    (fun η => congrArg RationalChange.l (h z z η)) γ p).1
  have he : (F z).comp a = b.comp (F x) := h x z γ
  have hh : b.l.mulVec '' ((F x).l.mulVec '' piece V.label (V.H x x) p) = b.l.mulVec '' piece W.label (W.H x x) p := by
    rw [← RationalChange.comp_image, ← he, RationalChange.comp_image]
    change (F z).l.mulVec '' piece V.label (a.l * V.H x x) p = piece W.label (b.l * W.H x x) p at hi
    simpa only [piece, columnSpace_mul] using hi
  exact (b.reverse_image hh).symm.trans (b.reverse_image rfl)

theorem step_image (x : X) (p : ℤ) :
    (F x).l.mulVec '' step V.label (V.H x x) p = step W.label (W.H x x) p :=
  (F x).step_image (V.polarized _ _ (V.covers x)).basis (W.polarized _ _ (W.covers x)).basis
    (h.piece_image hv hw hV hW x) p

end FlatIdentification
end ZilberPink.Coordinates.Variation
