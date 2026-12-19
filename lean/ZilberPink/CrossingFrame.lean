import ZilberPink.CrossingShift

/-!
# Deck transformations of polarized frames on a product

Transport to an arbitrary reference point conjugates the
coordinate turns by a single change of marking.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter PuncturedCube Energy.Hermitian.EndCover
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {f : Vec d → X} (h : PuncturedCube.Holomorphic M f)
    {z : X} (η : Path (h.expMap (base d)) (M.point z))

noncomputable def cubeMark (t : logRegion d) : RationalChange r :=
  V.transportChange η * V.parallelMark h.expMap (base d) t

noncomputable def cubeFrame (t : logRegion d) : Mat r :=
  (V.cubeMark h η t).l * V.H (M.value (h.expMap t)) (M.value (h.expMap t))

noncomputable def cubeTurn (i : Fin d) : RationalChange r :=
  V.cubeMark h η (shift (Pi.single i 1) (base d)) * (V.transportChange η)⁻¹

theorem cubeMark_reached (t : logRegion d) :
    ∃ γ : Path (h.expMap t) (M.point z), V.transportChange γ = V.cubeMark h η t :=
  ⟨((PathConnectedSpace.somePath t (base d)).map h.expMap.continuous).trans η,V.transportChange_trans_mul ..⟩

theorem cubeTurn_monodromy (i : Fin d) : V.cubeTurn h η i ∈ V.monodromyGroup z := by
  let a : Fin d → ℤ := Pi.single i 1
  obtain ⟨γ,hγ⟩ := V.cubeMark_reached h η (shift a (base d))
  let δ := γ.cast (h.shift a (base d)).symm rfl
  refine ⟨η.symm.trans δ,?_⟩
  rw [V.transportChange_trans_mul,V.transportChange_symm,V.transportChange_eq_of_same δ γ (fun _ => rfl),hγ]
  rfl

theorem cubeMark_shift (i : Fin d) (m : ℕ) (t : logRegion d) :
    V.cubeMark h η (shift (m • Pi.single i 1) t) = V.cubeTurn h η i ^ m * V.cubeMark h η t := by
  let a : Fin d → ℤ := Pi.single i 1
  have he (u) : V.cubeMark h η (shift a u) = V.cubeTurn h η i * V.cubeMark h η u := by
    unfold cubeTurn cubeMark
    rw [V.parallelMark_symmetry h.expMap (base d) _ (h.shift a)]
    simp only [mul_assoc,inv_mul_cancel_left,a]
  induction m with
  | zero => rw [zero_smul,shift_zero,pow_zero,one_mul]
  | succ m ih => rw [succ_nsmul',shift_add,he,ih,pow_succ',mul_assoc]

theorem cubeFrame_shift (i : Fin d) (m : ℕ) (t : logRegion d) :
    V.cubeFrame h η (shift (m • Pi.single i 1) t) = (V.cubeTurn h η i ^ m).l * V.cubeFrame h η t := by
  unfold cubeFrame
  rw [h.shift,V.cubeMark_shift,RationalChange.mul_l,mul_assoc]

theorem horizontal_cubeFrame (t : logRegion d) (i : Fin d) (w : ℂ) (hw : w ∈ upper) :
    PuncturedLine.HorizontalAt V.weight V.label (V.Q z) (V.cubeFrame h η ∘ liftLine t i) w := by
  let a := liftLine t i
  let g := M.value ∘ h.expMap ∘ a
  have hf : V.FlatAt z g (V.cubeMark h η ∘ a) w := by
    refine ⟨V.cubeMark_reached h η (a w),?_⟩
    filter_upwards [(continuousAt_liftLine t i hw).eventually (V.parallelMark_near h.expMap (base d) (a w))]
      with y hy
    obtain ⟨hy,he⟩ := hy
    refine ⟨hy,?_⟩
    change V.transportChange η * V.parallelMark h.expMap (base d) (liftLine t i y) = _
    rw [he,← mul_assoc]
    rfl
  exact V.horizontalAt_of_flatAt hf (h.line t i hw)

end ZilberPink.Coordinates.Variation
