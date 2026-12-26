import ZilberPink.Spectrum.Origin.Wires
import ZilberPink.Spectrum.Presentations.Readings
import ZilberPink.Spectrum.Reference.Catalogue

/-!
# Row images of generators in a panel

On common cloud alphabets a matrix identity between two
operands identifies the corresponding elements of the volume
lattice. The operands may have distinct names. We compare
their join with a self-join after removing the singleton tags.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter Matrix
noncomputable section
variable {γ : Type} [Fintype γ] (H : Reading γ) (t s : γ)

open private tag from ZilberPink.Spectrum.Origin.Wires in
theorem Reading.atom_wire : Formula.atom t H.d 0 = H.data.wire t := by
  classical
  unfold Formula.atom Data.wire
  congr 1
  ext (i|i) x
  · exact Empty.elim i
  obtain ⟨j,rfl⟩ := (tag (fun _ : γ => Fin H.d) t).surjective x
  let A : Matrix (Fin H.d) (Fin H.d) ℂ :=
    letI := Classical.decEq (Fin H.d)
    1
  let e := tag (fun _ : γ => Fin H.d) t
  change (if i = j then (Real.exp 0 : ℂ) else 0) = A i (e.symm (e j))
  rw [e.symm_apply_apply]
  simp [A,one_apply]

namespace Reading
open private tag Data.columns Data.output_wire from ZilberPink.Spectrum.Origin.Wires

private abbrev wire : System H.data.X (Fin H.d) := H.data.wire t

private def label (j : H.κ) : H.D j ≃ Alphabet H.data.D (H.data.wire t).μ j :=
  tag (fun _ : γ => H.D j) t

variable (g : Matrix (Fin H.d) (Fin H.d) ℂ) (hg : g.det ≠ 0)

private theorem assignment_eq (hw : H.W t = g*H.W s) :
    (H.data.assignment (H.wire t)).submatrix id (Equiv.piCongrRight (H.label t)) =
      (H.data.assignment ((H.wire s).change g hg)).submatrix id (Equiv.piCongrRight (H.label s)) := by
  ext (u|u) x
  · exact Empty.elim u
  change H.data.output (H.wire t) u (Data.columns H.data t x) =
    H.data.output ((H.wire s).change g hg) u (Data.columns H.data s x)
  rw [H.data.output_change,Matrix.mul_apply]
  have he (v : γ) (r : Fin H.d) : H.data.output (H.wire v) r (Data.columns H.data v x) =
      H.W v r (H.e x) := congrFun (congrFun (Data.output_wire H.data v) r) x
  simp only [he,hw,Matrix.mul_apply]

private theorem image_volumes (hw : H.W t = g*H.W s) :
    let A := H.wire t
    let B := (H.wire s).change g hg
    H.data.original A = H.data.original B ∧
      H.data.original (A.join B) = H.data.original (B.join B) := by
  let A := H.wire t
  let B := (H.wire s).change g hg
  let P := H.data
  let U := P.eval
  have he := H.assignment_eq t s g hg hw
  have hA := U.ppVolume_columns P.positive P.nonneg P.h P.place (P.assignment A) (H.label t)
  have hB := U.ppVolume_columns P.positive P.nonneg P.h P.place (P.assignment B) (H.label s)
  have hAB := U.ppVolume_join_columns P.positive P.nonneg P.h P.place (P.assignment A)
    (P.assignment B) (H.label t) (H.label s)
  have hBB := U.ppVolume_join_columns P.positive P.nonneg P.h P.place (P.assignment B)
    (P.assignment B) (H.label s) (H.label s)
  erw [he] at hA hAB
  exact ⟨hA.symm.trans hB,
    (P.original_join A B).trans (hAB.symm.trans (hBB.trans (P.original_join B B).symm))⟩

end Reading

variable {α : Type*} {L : Ultrafilter α} (P : Panel L γ)

theorem Panel.run_leaf (i : α) : (P.run (Expr.leaf t)).sys i = (P.read i).data.wire t := by
  change Formula.atom t _ (P.R*0/(P.read i).τ) = _
  rw [mul_zero,zero_div]
  exact (P.read i).atom_wire t

theorem Panel.generator_change (g : ∀ i, Matrix (P.V i) (P.V i) ℂ) (hg : ∀ i, (g i).det ≠ 0)
    (h : ∀ᶠ i in (L : Filter α), (P.read i).W t = g i * (P.read i).W s) :
    P.generator t = Family.changeMap g hg (P.generator s) := by
  let C := P.scales.calculus P.V
  let A := P.run (Expr.leaf t)
  let B := (P.run (Expr.leaf s)).change g hg
  have hv : ∀ᶠ i in (L : Filter α), A.original i = B.original i ∧
      (A.join B).original i = (B.join B).original i := by
    filter_upwards [h] with i hi
    obtain ⟨he,hj⟩ := (P.read i).image_volumes t s (g i) (hg i) hi
    simp only [Family.original,Family.join,Family.change,A,B,Panel.run_leaf]
    exact ⟨congrArg (· / P.scales.s i) he,congrArg (· / P.scales.s i) hj⟩
  have hval (a b : Family P.scales P.V)
      (he : ∀ᶠ i in (L : Filter α), a.original i = b.original i) : a.value = b.value :=
    le_antisymm (Asymptotic.mk_le_of_eventually_le _ (he.mono fun _ hi => hi.le))
      (Asymptotic.mk_le_of_eventually_le _ (he.mono fun _ hi => hi.ge))
  have hj : C.value (C.point A ⊔ C.point B) = C.value (C.point B ⊔ C.point B) :=
    hval (A.join B) (B.join B) (hv.mono fun _ hi => hi.2)
  rw [sup_idem] at hj
  exact C.eq_of_value_eq ((C.le_iff_value _ _).mpr hj) (hval A B (hv.mono fun _ hi => hi.1))

end
end ZilberPink.Spectrum.Presentation

/-!
## A common source for the operators of a panel

Undo one invertible row action to obtain the same source
for every operator. There is no need for an identity
generator in the catalogue.
-/

namespace ZilberPink.Spectrum.Presentation
open Matrix Filter
noncomputable section
variable {γ : Type} [Fintype γ]

theorem System.change_mul {X : γ → Type} [∀ t, Fintype (X t)] {V : Type} [Fintype V] [DecidableEq V]
    (A : System X V) (g h : Matrix V V ℂ) (hg : g.det ≠ 0) (hh : h.det ≠ 0)
    (hp : (g*h).det ≠ 0) : (A.change h hh).change g hg = A.change (g*h) hp := by
  classical
  let G (b : Matrix V V ℂ) := fromBlocks (1 : Matrix A.I A.I ℂ) 0 0 b
  unfold System.change
  congr 1
  change G g * (G h * A.rows) = G (g*h) * A.rows
  rw [← Matrix.mul_assoc]
  simp [G,fromBlocks_multiply]

variable {α : Type*} {l : Filter α} {M : Scales l} {V : α → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem Family.changeMap_mul (g h : ∀ i, Matrix (V i) (V i) ℂ)
    (hg : ∀ i, (g i).det ≠ 0) (hh : ∀ i, (h i).det ≠ 0)
    (hp : ∀ i, (g i*h i).det ≠ 0) (x : (M.calculus V).Space) :
    changeMap g hg (changeMap h hh x) = changeMap (fun i => g i*h i) hp x := by
  obtain ⟨A,rfl⟩ := (M.calculus V).point_surjective x
  simp only [changeMap_point]
  exact congrArg (M.calculus V).point (Family.ext _ _ (funext fun i =>
    (A.sys i).change_mul (g i) (h i) (hg i) (hh i) (hp i)))

namespace Panel
variable {L : Ultrafilter α} (P : Panel L γ) (s t : γ)

private theorem inverse_det (i : α) : ((P.read i).W s)⁻¹.det ≠ 0 := by
  simp [det_nonsing_inv,(P.read i).hW]

def source : P.space :=
  Family.changeMap (fun i => ((P.read i).W s)⁻¹) (P.inverse_det s) (P.generator s)

theorem generator_source :
    P.generator t = Family.changeMap (fun i => (P.read i).W t) (fun i => (P.read i).hW t)
      (P.source s) := by
  have hp i : ((P.read i).W t * ((P.read i).W s)⁻¹).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero ((P.read i).hW t) (P.inverse_det s i)
  rw [source,Family.changeMap_mul _ _ _ _ hp]
  refine P.generator_change t s _ hp (Eventually.of_forall fun i => ?_)
  rw [Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ((P.read i).hW s)),mul_one]

theorem source_eq : P.source s = P.source t := by
  conv_rhs => rw [source,P.generator_source s t]
  obtain ⟨A,hA⟩ := (P.scales.calculus P.V).point_surjective (P.source s)
  simp only [← hA,Family.changeMap_point,Family.change_inv]

theorem exists_source [Nonempty γ] :
    ∃ Q : P.space, ∀ t, P.generator t =
      Family.changeMap (fun i => (P.read i).W t) (fun i => (P.read i).hW t) Q :=
  ⟨P.source (Classical.arbitrary γ), P.generator_source _⟩

end Panel
end
end ZilberPink.Spectrum.Presentation
