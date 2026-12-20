import ZilberPink.ClosedFamilyContinuityLimit

/-! The Hodge torus action on the common loop span is unique even when the original marked filtration is not. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open AffineLine PathCover Arithmetic

variable {A : ModelObj} {z : A.X} {V U : Variation A.M r} {B C X T : Mat r}
    {α : Type} {l : Filter α} {F : α → Mat r}

def adjValue (w : ℤ) (a : Fin r → ℤ) (t : ℂ) (X B : Mat r) :=
  torusOperator w a B t * X * (torusOperator w a B t)⁻¹

theorem torus_limit (hB : Polarized w a Q B) (hf : ∀ᶠ i in l, Polarized w a Q (F i))
    (hp : Tendsto (fun i => parts a (F i)) l (𝓝 (parts a B))) (t : ℂ) :
    Tendsto (fun i => torusOperator w a (F i) t) l (𝓝 (torusOperator w a B t)) := by
  have h₀ : carry a B (parts a B) = B := by rw [carry,(splits_parts hB).align_self,one_mul]
  have hh := ((continuous_carry (a:=a) (B:=B)).tendsto _).comp hp
  rw [h₀] at hh
  have hu : ContinuousAt (fun M : Mat r => M⁻¹) B := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hB.basis
  have hv : ContinuousAt (fun M : Mat r => torusOperator w a M t) B :=
    (continuousAt_id.mul continuousAt_const).mul hu
  apply (hv.tendsto.comp hh).congr'
  filter_upwards [hf,hp.eventually (Good.self hB).near] with i hi hk
  have hd := (hk.carried hB hi).1
  exact torusOperator_eq_of_pieces_eq w _ _ _ _ hd hi.basis
    (pieces_eq_of_parts hd hi.basis ((splits_parts hi).parts_align hB hk.1)) t

theorem adjValue_limit (hB : Polarized w a Q B) (hf : ∀ᶠ i in l, Polarized w a Q (F i))
    (hp : Tendsto (fun i => parts a (F i)) l (𝓝 (parts a B))) {t : ℂ} (ht : t ≠ 0) (X : Mat r) :
    Tendsto (fun i => adjValue w a t X (F i)) l (𝓝 (adjValue w a t X B)) := by
  have h := ((torus_limit hB hf hp t).mul_const X).mul (torus_limit hB hf hp t⁻¹)
  rw [←torusOperator_inverse _ _ hB.basis ht] at h
  apply h.congr'
  filter_upwards [hf] with i hi
  rw [adjValue,torusOperator_inverse _ _ hi.basis ht]

theorem adjValue_eq (hw : V.weight=U.weight) (he : V.integerPiMatrices z=U.integerPiMatrices z)
    (q : A.Universal z) {t : ℂ} (ht : t ≠ 0) (hx : X ∈ V.loopSpan z) :
    adjValue V.weight V.label t X (V.weilFrame q) ∈ V.loopSpan z ∧
      adjValue V.weight V.label t X (V.weilFrame q) = adjValue U.weight U.label t X (U.weilFrame q) := by
  obtain ⟨δ,hf⟩ := common_weilFrame (r:=r) q
  rw [←hf,←hf]
  exact (loopMap_of_rep he).equivariant hw A.smooth (V.joint_transported_torus U hw δ ht) hx

theorem deck_adjValue_unique (D : DeckFiltration A z V.weight V.label (V.Q z))
    (h : D.IntegralAction (V.integerPiMatrices z)) (q : A.Universal z)
    {t : ℂ} (ht : t ≠ 0) (hx : X ∈ V.loopSpan z) :
    adjValue V.weight V.label t X (D.H q) = adjValue V.weight V.label t X (V.weilFrame q) := by
  letI := A.M.pathConnected_points
  obtain ⟨S⟩ := exists_deckSections (A.M.point z) (TraceBound.base_hasBasis A.smooth)
  let U := D.variation _ h S
  have hh := (adjValue_eq (V:=V) (U:=U) rfl (D.integerPi_eq _ h S).symm q ht hx).2
  have he : torusOperator V.weight V.label (D.H q) t = torusOperator U.weight U.label (U.weilFrame q) t :=
    torusOperator_eq_of_pieces_eq _ _ _ _ _ (D.polarized q).basis (U.polarized_weilFrame q).basis
      (pieces_eq_of_parts (D.polarized q).basis (U.polarized_weilFrame q).basis (section_parts D h S q).symm) _
  rw [hh,adjValue,adjValue,he]

theorem Gauge.span_commute {S : Set (Mat r)} (hg : Gauge S Q T) (hx : X ∈ Submodule.span ℂ S) : X*T=T*X := by
  induction hx using Submodule.span_induction with
  | mem X hx => exact hg.commute X hx
  | zero => simp
  | add _ _ _ _ h h' => rw [add_mul,mul_add,h,h']
  | smul _ _ _ h => rw [Matrix.smul_mul,Matrix.mul_smul,h]

theorem Gauge.adjValue {S : Set (Mat r)} (hg : Gauge S Q T) {t : ℂ}
    (hx : X ∈ Submodule.span ℂ S) (hy : adjValue w a t X B ∈ Submodule.span ℂ S) :
    adjValue w a t X (T*B) = adjValue w a t X B := by
  have hu := isUnit_iff_ne_zero.mpr hg.basis
  have he : torusOperator w a (T*B) t = T * torusOperator w a B t * T⁻¹ := by
    simp only [torusOperator,Matrix.mul_inv_rev,mul_assoc]
  have hh : T⁻¹ * X * T = X := by rw [mul_assoc,hg.span_commute hx,nonsing_inv_mul_cancel_left _ _ hu]
  calc
    _ = T * (torusOperator w a B t * (T⁻¹ * X * T) * (torusOperator w a B t)⁻¹) * T⁻¹ := by
      simp only [ClosedFamily.adjValue,he,Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ hu,mul_assoc]
    _ = T * ClosedFamily.adjValue w a t X B * T⁻¹ := by rw [hh]; rfl
    _ = _ := by rw [←hg.span_commute hy,mul_nonsing_inv_cancel_right _ _ hu]

variable {P : Finset ℂ} {x : punctured P}

theorem Sample.loopSpan_eq (s : Sample x w a Q) :
    Submodule.span ℂ (Set.range (imageMatrix (A:=plane P) s.rep)) = s.V.loopSpan (mark (s.e x)) := by
  rw [s.range_eq,Sample.matrices,Variation.loopMatrices_range]
  rfl

theorem Sample.adjValue_mem (s : Sample x w a Q) {t : ℂ} (ht : t ≠ 0)
    (hx : X ∈ Submodule.span ℂ (Set.range (imageMatrix (A:=plane P) s.rep))) (q : Surface x) :
    adjValue w a t X (s.frame q) ∈ Submodule.span ℂ (Set.range (imageMatrix (A:=plane P) s.rep)) := by
  rw [s.loopSpan_eq] at hx ⊢
  have hh := (adjValue_eq (A:=plane s.D) (z:=mark (s.e x)) (V:=s.V) (U:=s.V) rfl rfl (imagePath s.map q) ht hx).1
  rwa [s.weight,s.label] at hh

end
end ZilberPink.Coordinates.ClosedFamily
