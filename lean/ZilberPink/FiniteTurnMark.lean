import ZilberPink.FiniteTurnSlice

/-!
# Orders of the peripheral actions on a face
-/

namespace ZilberPink.Coordinates.Variation

open Set PuncturedCube

variable {X : Type} [TopologicalSpace X] {n d r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {g : Vec d → X} (h : Holomorphic M g) {p : Vec d} (hp : ‖p‖ < 1)

noncomputable def turnAt (i : Fin d) : RationalChange r :=
  V.parallelMark h.expMap (base d) (shift (Pi.single i 1) (base d))

private theorem faceMark (t : logRegion d) :
    V.parallelMark h.expMap (base d) (logFace hp t) =
      V.parallelMark h.expMap (base d) (logFace hp (base d)) *
        V.parallelMark (h.on_face hp).expMap (base d) t := by
  let γ := PathConnectedSpace.somePath t (base d)
  rw [V.parallelMark_trans h.expMap (base d) (γ.map (logFace hp).continuous),
    V.parallelMark_path (h.on_face hp).expMap (base d) γ]
  exact congrArg (_ * ·) (V.transportChange_eq_of_same _ _
    fun t => congrArg (M.point ∘ g) (logFace_exp hp (γ t)))

theorem finite_face_turn_iff (i : Fin d) :
    IsOfFinOrder (V.turnAt (h.on_face hp) i) ↔ (p i = 0 → IsOfFinOrder (V.turnAt h i)) := by
  let e := V.parallelMark h.expMap (base d) (logFace hp (base d))
  let b := V.turnAt (h.on_face hp) i
  have he := V.faceMark h hp (shift (Pi.single i 1) (base d))
  rw [logFace_shift] at he
  change IsOfFinOrder b ↔ _
  by_cases hi : p i = 0
  · rw [if_pos hi,V.parallelMark_symmetry h.expMap (base d) _ (h.shift _)] at he
    have ha : V.turnAt h i * e = e * b := he
    have hc : V.turnAt h i = (MulAut.conj e).toMonoidHom b :=
      (eq_mul_inv_iff_mul_eq).mpr ha
    rw [hc,Function.Injective.isOfFinOrder_iff (f := (MulAut.conj e).toMonoidHom) (MulAut.conj e).injective]
    exact ⟨fun h _ => h,fun h => h hi⟩
  rw [if_neg hi,shift_zero] at he
  have hb : b = 1 := mul_left_cancel (show e * b = e * 1 from he.symm.trans (mul_one _).symm)
  simp [hi,hb]

theorem finiteTurns_on_face :
    V.FiniteTurns (h.on_face hp) ↔ ∀ i, p i = 0 → IsOfFinOrder (V.turnAt h i) :=
  forall_congr' (V.finite_face_turn_iff h hp)

end ZilberPink.Coordinates.Variation
