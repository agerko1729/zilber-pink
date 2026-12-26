import ZilberPink.Spectrum.Products.Slice
import ZilberPink.Spectrum.Reference.Catalogue

/-!
# Conditioning coordinate outputs

Choose any basis of rows for a single generator, set the
selected coordinates to zero, and read a disjoint set of
outputs. The basis can vary while the underlying catalogue
stays fixed. More equations give an
inclusion in the reverse direction. When the conditional
volumes agree modulo a vanishing error at the common scale,
the two systems define the same point of the quotient lattice.
See §B5 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open Matrix Filter
open scoped Topology
noncomputable section

namespace Data
variable (P : Data)

/-- Retain the geometric and arithmetic data and use a single generator. -/
abbrev singleRows {L : Type} [Fintype L] {D : P.κ → Type} [∀ j, Fintype (D j)]
    (A : Matrix L (∀ j, D j) ℂ) (hf : Full A) : Data :=
  { P with
    γ := Unit
    types := inferInstance
    X := fun _ => L
    finiteX := fun _ => inferInstance
    D := fun _ => D
    finiteD := fun _ _ => inferInstance
    generator := fun _ => A
    full := fun _ => hf }

variable (t : P.γ) [DecidableEq (P.X t)] (G : Matrix (P.X t) (P.X t) ℂ) (hG : G.det ≠ 0)
    (e o : Finset (P.X t)) (ho : Disjoint e o)
open private tag from ZilberPink.Spectrum.Origin.Wires

def condition : System P.X ↥o where
  μ := (P.wire t).μ
  I := ↥e
  rows := G.submatrix (Subtype.val ∘ Equiv.Finset.union e o ho) (tag P.X t).symm
  full := by
    have hf : Full G := rank_of_isUnit G ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hG))
    exact (hf.columns (tag P.X t).symm).submatrix
      (Subtype.val_injective.comp (Equiv.Finset.union e o ho).injective)

@[simp] theorem count_condition : P.count (P.condition t G hG e o ho) = 1 := P.count_wire t
@[simp] theorem dimension_condition : P.dimension (P.condition t G hG e o ho) = Fintype.card (P.X t) :=
  P.dimension_wire t

theorem condition_act (z : Inputs P.X (P.wire t).μ) (y : ↥o → ℂ) :
    (P.condition t G hG e o ho).act z y ↔
      (∀ i : ↥e, G.mulVec (z t ⟨rfl⟩) i = 0) ∧ (∀ i : ↥o, G.mulVec (z t ⟨rfl⟩) i = y i) := by
  let u := tag P.X t
  have he (i : P.X t) :
      (∑ j, G i (u.symm j) * z j.1.1 j.1.2 j.2) = G.mulVec (z t ⟨rfl⟩) i := by
    rw [← u.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rfl
  constructor
  · intro h
    exact ⟨fun i => (he i.val).symm.trans (congrFun h (.inl i)),
      fun i => (he i.val).symm.trans (congrFun h (.inr i))⟩
  rintro ⟨h,h'⟩
  funext i
  cases i with
  | inl i => exact (he i.val).trans (h i)
  | inr i => exact (he i.val).trans (h' i)

theorem condition_literal {e' : Finset (P.X t)} (ho' : Disjoint e' o) (he : e ⊆ e') :
    (P.condition t G hG e' o ho').Literal (P.condition t G hG e o ho) 1 := by
  refine ⟨id,uniform_id,fun z y hz => ?_⟩
  obtain ⟨h,h'⟩ := (P.condition_act t G hG e' o ho' z y).mp hz
  exact (P.condition_act t G hG e o ho z y).mpr ⟨fun i => h ⟨i,he i.property⟩,h'⟩

theorem original_condition :
    P.original (P.condition t G hG e o ho) =
      P.slice (G * P.generator t) (e ∪ o) - P.slice (G * P.generator t) e := by
  let T := P.condition t G hG e o ho
  let d j := tag (fun i => P.D i j) t
  let f := Equiv.Finset.union e o ho
  let A := (G * P.generator t).submatrix (Subtype.val : ↥(e ∪ o) → P.X t) id
  have h : (P.assignment T).submatrix id (Equiv.piCongrRight d) = A.submatrix f id := by
    ext r x
    let u := tag P.X t
    let K := copies P.X P.D P.generator (Formula.leaf t).μ
    have hv (v) : K (u v) (Equiv.piCongrRight d x) = P.generator t v x :=
      stackRows_at (fun a : Sigma (Formula.leaf t).μ => P.X a.1) (fun a => P.D a.1)
        (fun a => P.generator a.1) (Formula.first t) v x
    change (∑ v, G (f r).val (u.symm v) * K v (Equiv.piCongrRight d x)) = _
    rw [← u.sum_comp]
    simp only [Equiv.symm_apply_apply,hv]
    rfl
  change P.eval.ppVolume P.positive P.nonneg P.h P.place _ (P.assignment T) = _
  erw [← P.eval.ppVolume_columns P.positive P.nonneg P.h P.place (P.assignment T) d,h]
  change P.rowVolume (A.submatrix f id) - P.slice (G * P.generator t) e = _
  rw [P.rowVolume_submatrix]
  rfl

end Data

namespace Scales
variable {α : Type*} {l : Filter α} (M : Scales l)

abbrev singleRows {L : α → Type} [∀ i, Fintype (L i)] {D : ∀ i, (M.P i).κ → Type}
    [∀ i j, Fintype (D i j)] (A : ∀ i, Matrix (L i) (∀ j, D i j) ℂ) (hf : ∀ i, Full (A i)) : Scales l :=
  { M with P := fun i => (M.P i).singleRows (A i) (hf i) }

variable (t : ∀ i, (M.P i).γ) [∀ i, DecidableEq ((M.P i).X (t i))] {C : ℝ}
    (G : ∀ i, Matrix ((M.P i).X (t i)) ((M.P i).X (t i)) ℂ) (hG : ∀ i, (G i).det ≠ 0)
    (hc : ∀ᶠ i in l, (Fintype.card ((M.P i).X (t i)):ℝ) ≤ C * M.s i)
    (e e' o : ∀ i, Finset ((M.P i).X (t i))) (ho : ∀ i, Disjoint (e i) (o i))
    (ho' : ∀ i, Disjoint (e' i) (o i))

def condition : Family M (fun i => ↥(o i)) where
  sys i := (M.P i).condition (t i) (G i) (hG i) (e i) (o i) (ho i)
  size := ⟨C,0,hc.mono fun i hi => by simpa using hi⟩

theorem condition_eq (he : ∀ᶠ i in l, e i ⊆ e' i)
    (hv : Tendsto (fun i =>
      let F := (M.P i).slice (G i * (M.P i).generator (t i))
      ((F (e i ∪ o i) - F (e i)) - (F (e' i ∪ o i) - F (e' i))) / M.s i) l (𝓝 0)) :
    (M.calculus _).point (M.condition t G hG hc e o ho) =
      (M.calculus _).point (M.condition t G hG hc e' o ho') := by
  symm
  apply (M.calculus _).eq_of_value_eq
  · apply (M.calculus _).le_of_inc
    exact he.mono fun i hi => (M.P i).condition_literal (t i) (G i) (hG i) (e i) (o i) (ho i) (ho' i) hi
  symm
  apply (Asymptotic.mk_eq _ _ _).mpr
  simpa only [Family.original,condition,Data.original_condition,← sub_div] using hv

end Scales
end
end ZilberPink.Spectrum.Presentation

/-!
## Completing the equation and output rows

Independent rows on a wire register can occupy coordinate
slots in a full basis. Adding the remaining slots leaves the
register labels and their wire blocks unchanged. See §§B4–B5 of
OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
open Matrix Presentation
noncomputable section
variable {I L : Type} [Fintype I] [Fintype L] [DecidableEq L] {A : Matrix I L ℂ}

namespace Presentation.Full

theorem complete_basis (hA : Full A) :
    ∃ (G : Matrix L L ℂ) (e : I ↪ L), G.det ≠ 0 ∧ G.submatrix e id = A := by
  classical
  have hi := (full_iff A).mp hA
  let b := Module.Basis.extend hi.linearIndepOn_id
  let p := b.indexEquiv (Pi.basisFun ℂ L)
  let q : I ↪ hi.linearIndepOn_id.extend (Set.subset_univ _) :=
    ⟨fun i => ⟨A.row i,hi.linearIndepOn_id.subset_extend _ (Set.mem_range_self i)⟩,
      fun _ _ h => hi.injective (congrArg Subtype.val h)⟩
  let G : Matrix L L ℂ := fun i => b (p.symm i)
  have hg : IsUnit G := linearIndependent_rows_iff_isUnit.mp (b.linearIndependent.comp _ p.symm.injective)
  refine ⟨G,q.trans p.toEmbedding,((isUnit_iff_isUnit_det _).mp hg).ne_zero,?_⟩
  ext i j
  change b (p.symm (p (q i))) j = _
  rw [Equiv.symm_apply_apply]
  exact congrFun (Module.Basis.extend_apply_self hi.linearIndepOn_id (q i)) j

def slots (hA : Full A) : I ↪ L := hA.complete_basis.choose_spec.choose

end Presentation.Full

namespace Complement.Blocks
variable {κ : Type} {D : κ → Type} {u : L ↪ ∀ j, D j} (T : Complement.Blocks u) (hA : Full A)

def frame : Frame D L where
  G := hA.complete_basis.choose
  det := hA.complete_basis.choose_spec.choose_spec.1
  u := u
  T := T

theorem frame_basis : (T.frame hA).G.submatrix hA.slots id = A :=
  hA.complete_basis.choose_spec.choose_spec.2

theorem frame_rows [Fintype κ] : (T.frame hA).rows.submatrix hA.slots id = A * labels u := by
  change (T.frame hA).G.submatrix hA.slots id * labels u = _
  rw [T.frame_basis]

end Complement.Blocks
end
end ZilberPink.Spectrum
