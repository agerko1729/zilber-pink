import ZilberPink.GlobalCounts.Hyperplanes
import ZilberPink.GlobalCounts.Witness
import ZilberPink.PeriodBounds.Dependence

/-! # Polynomial conditions for incidence with a linear section -/

namespace ZilberPink.Coordinates.LinearDegree
open Set HorizontalDimension MvPolynomial
open private plane plane_closed regular_ratio from ZilberPink.GlobalCounts.Hyperplanes
noncomputable section

variable {B : ModelObj} {Y : Subvariety B.X} {m n : ℕ}

private theorem parameter_relation {I J : Type} [Fintype I] [Fintype J]
    (hd : sdim Y + Fintype.card J < Fintype.card I)
    (d : Vec B.n) (L : I → J → Vec B.n) :
    ∃ p : MvPolynomial I ℂ, p ≠ 0 ∧ ∀ x ∈ (Y : Set B.X), d ⬝ᵥ B.M.rep x ≠ 0 →
      ∀ c : J → ℂ, eval (fun i => ∑ j, c j * (L i j ⬝ᵥ B.M.rep x / (d ⬝ᵥ B.M.rep x))) p = 0 := by
  classical
  by_cases h : ∃ x ∈ (Y : Set B.X), d ⬝ᵥ B.M.rep x ≠ 0
  swap
  · exact ⟨1, one_ne_zero, fun x hx he => (h ⟨x, hx, he⟩).elim⟩
  obtain ⟨x, hx, he⟩ := h
  let U := (plane B d)ᶜ
  have ho : IsOpen U := (plane_closed d).isOpen_compl
  letI := B.irreducible_openPart ho ⟨x, he⟩
  let P : SmoothPiece B (whole B.X) :=
    ⟨B.openPart ho, Subtype.val, (B.M.sameCoordinates_restrictOpen ho).regular,
     Topology.IsEmbedding.subtypeVal, U, ho, Subtype.range_val.trans (inter_univ _).symm⟩
  obtain ⟨T, hT, _⟩ := OrbitLoss.lift_on_piece P (le_whole Y) (x := ⟨x, he⟩) hx
  have hmem (u : P.B.X) (hu : P.val u ∈ (Y : Set B.X)) : u ∈ (T : Set P.B.X) := by
    have hind : Topology.IsInducing P.val := Topology.IsEmbedding.subtypeVal.isInducing
    rw [←T.isClosed.closure_eq, hind.closure_eq_preimage_closure_image]
    exact (show P.val u ∈ (P.regular.imageClosure T : Set B.X) from hT.symm ▸ hu)
  let A := MultiGraph.affine (Fintype.card J)
  let D := P.B.product A
  let e := Fintype.equivFin I
  let k := Fintype.equivFin J
  let t (z : D.X) (j : J) := AffinePrincipal.vec _ z.snd (k j)
  let r (i : I) (j : J) (u : P.B.X) := L i j ⬝ᵥ B.M.rep (P.val u) / (d ⬝ᵥ B.M.rep (P.val u))
  have hr i j : Scalar P.B (r i j) := regular_ratio (B := P.B) (L i j) d (fun u => u.property)
  let f (z : D.X) (a : Fin (Fintype.card I)) := ∑ j, t z j * r (e.symm a) j z.fst
  have ht' j : Scalar D (fun z => t z j) :=
    (AffinePrincipal.sliceCoord_regular _ one_ne_zero (k j)).comp (P.B.M.regular_snd A.M)
  have hf a : Scalar D (fun z => f z a) := Scalar.sum _ fun j _ =>
    (ht' j).mul
      ((hr (e.symm a) j).comp (P.B.M.regular_fst A.M))
  let H : Subvariety D.X := P.B.M.productVariety A.M T (whole A.X)
  let C := MultiGraph.affine (Fintype.card I)
  have hg : D.M.RegularInCharts C.M (PeriodAffine.into ∘ f) := PeriodAffine.regular_tuple hf
  let Z := hg.imageClosure H
  have hz : (Z : Set C.X) ≠ univ := by
    intro h
    have hh : Z = whole C.X := SetLike.coe_injective h
    have hl : sdim Z ≤ sdim H := hg.sdim_imageClosure_le H
    rw [hh, show sdim (whole C.X) = Fintype.card I from AffinePrincipal.dimension _ _,
      show sdim H = _ from P.B.M.sdim_productVariety A.M T (whole A.X),
      show sdim (whole A.X) = Fintype.card J from AffinePrincipal.dimension _ _,
      ←CodimensionTest.dim_piece P T, hT] at hl
    exact hd.not_ge hl
  obtain ⟨q, hq, hv⟩ := AffinePrincipal.exists_separator _ _ Z.isClosed hz
  refine ⟨rename e.symm q, fun h => hq (rename_injective _ e.symm.injective (h.trans (map_zero _).symm)), ?_⟩
  intro y hy hdy c
  let z : D.X := ⟨⟨y, hdy⟩, PeriodAffine.into (c ∘ k.symm)⟩
  have hzc : z ∈ (H : Set D.X) := ⟨hmem _ hy, mem_univ _⟩
  have ht j : t z j = c j := by
    change PeriodAffine.coords ((PeriodAffine.model _).point (PeriodAffine.into (c ∘ k.symm))) (k j) = _
    rw [PeriodAffine.coords_into, Function.comp_apply, k.symm_apply_apply]
  have h := hv (PeriodAffine.into (f z)) (subset_closure ⟨z, hzc, rfl⟩)
  rw [eval_rename]
  simpa only [PeriodAffine.into, AffinePrincipal.back_into, f, ht, r, Function.comp_def] using h

end
end ZilberPink.Coordinates.LinearDegree

/-!
## A dimension obstruction for simultaneous kernel equations
-/

namespace ZilberPink.Coordinates.LinearDegree
open Set

noncomputable section
variable {B : ModelObj} {Y : Subvariety B.X} {k m n : ℕ}
open Classical

private abbrev Free (q : Fin k → Fin n) := {j : Fin n // j ∉ range q}

private theorem kernel_pivot (A : Matrix (Fin k) (Fin n) ℂ) (q : Fin k → Fin n)
    (hi : Function.Injective q) (w : Fin n → ℂ) (hw : A.mulVec w = 0) (i : Fin k) :
    w (q i) * (A.submatrix id q).det +
      ∑ j : Free q, w j * (A.submatrix id (Function.update q i j.val)).det = 0 := by
  let M := A.submatrix id q
  let v (j : Fin n) := fun a => A a j
  let g (j : Fin n) := w j * M.cramer (v j) i
  have h : (∑ j, w j • v j) = 0 := by
    ext a
    simpa [v, Matrix.mulVec, dotProduct, mul_comm] using congrFun hw a
  have hg : ∑ j, g j = 0 := by
    have hr := congrArg M.cramer h
    simpa only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] using congrFun hr i
  have hp : ∑ j : range q, g j = w (q i) * M.det := by
    rw [←Equiv.sum_comp (Equiv.ofInjective q hi)]
    change (∑ j, g (q j)) = _
    have he (j) : M.cramer (v (q j)) = Pi.single j M.det := M.cramer_row_self _ j (fun _ => rfl)
    simp [g, he, Pi.single_apply, mul_ite]
  have he (j : Free q) : g j = w j * (A.submatrix id (Function.update q i j.val)).det := by
    unfold g
    rw [Matrix.cramer_apply]
    congr 2
    ext a b
    by_cases hb : b = i <;> simp [hb, M, v]
  have hp' : (∑ j : range q, g j) + (∑ j : Free q, g j) = 0 := by
    convert (Fintype.sum_subtype_add_sum_subtype (· ∈ range q) g).trans hg using 1
    congr!
  rw [hp] at hp'
  simpa only [he] using hp'

private theorem pivot_formula (A : B.X → Matrix (Fin k) (Fin n) ℂ)
    (d : (Fin k → Fin n) → Vec B.n)
    (hA : ∀ q z, ((A z).submatrix id q).det = d q ⬝ᵥ B.M.rep z)
    (q : Fin k → Fin n) (hi : Function.Injective q) (i : Fin n) :
    ∃ L : Free q → Vec B.n, ∀ z (w : Fin n → ℂ),
      d q ⬝ᵥ B.M.rep z ≠ 0 → (A z).mulVec w = 0 →
      w i = ∑ j : Free q, w j * (L j ⬝ᵥ B.M.rep z / (d q ⬝ᵥ B.M.rep z)) := by
  by_cases h : i ∈ range q
  · obtain ⟨a, rfl⟩ := h
    refine ⟨fun j => -d (Function.update q a j), fun z w hz hw => ?_⟩
    have h := kernel_pivot (A z) q hi w hw a
    simp only [hA] at h
    simp only [neg_dotProduct, ←mul_div_assoc, mul_neg, ←Finset.sum_div, Finset.sum_neg_distrib]
    exact (eq_div_iff hz).mpr (eq_neg_of_add_eq_zero_left h)
  let t : Free q := ⟨i, h⟩
  refine ⟨fun j => if j = t then d q else 0, fun z w hz _ => ?_⟩
  rw [Finset.sum_eq_single t]
  · simp [hz, t]
  · intro j _ hj; simp [hj]
  exact fun h => (h (Finset.mem_univ _)).elim

private theorem minor_chart (A : B.X → Matrix (Fin k) (Fin n) ℂ)
    (d : (Fin k → Fin n) → Vec B.n)
    (hA : ∀ q z, ((A z).submatrix id q).det = d q ⬝ᵥ B.M.rep z)
    (hd : sdim Y < (k * m : ℕ)) (q : Fin k → Fin n) :
    ∃ p : Pol m n, p ≠ 0 ∧ ∀ (v : Rows m n) z, z ∈ (Y : Set B.X) →
      ((A z).submatrix id q).det ≠ 0 → (∀ i, (A z).mulVec (fun j => v (i, j)) = 0) →
      MvPolynomial.eval v p = 0 := by
  by_cases hi : Function.Injective q
  swap
  · refine ⟨1, one_ne_zero, fun _ z _ h _ => ?_⟩
    apply False.elim
    apply hi
    intro i j he
    by_contra hn
    apply h
    exact Matrix.det_zero_of_column_eq hn (fun a => congrArg (A z a) he)
  have hr : Fintype.card (range q) = k := by rw [Set.card_range_of_injective hi, Fintype.card_fin]
  have hn : Fintype.card (Free q) + k = n := by
    have hkn : k ≤ n := by simpa using Fintype.card_le_of_injective q hi
    rw [Fintype.card_subtype_compl, hr, Fintype.card_fin, Nat.sub_add_cancel hkn]
  have hh : sdim Y + Fintype.card (Fin m × Free q) < Fintype.card (Fin m × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [show m*n = m * Fintype.card (Free q) + k*m by rw [Nat.mul_comm k m, ←Nat.mul_add, hn], Nat.cast_add]
    omega
  choose L hL using pivot_formula A d hA q hi
  let R (i : Fin m × Fin n) (j : Fin m × Free q) := if i.1 = j.1 then L i.2 j.2 else 0
  obtain ⟨p, hp, he⟩ := parameter_relation hh (d q) R
  refine ⟨p, hp, fun v z hz hq hv => ?_⟩
  rw [hA] at hq
  let c (j : Fin m × Free q) := v (j.1, j.2)
  have hev : (fun i => ∑ j, c j * (R i j ⬝ᵥ B.M.rep z / (d q ⬝ᵥ B.M.rep z))) = v := by
    funext ⟨i, t⟩
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simpa [R, c] using (hL t z (fun j => v (i, j)) hq (hv i)).symm
    · intro j _ hj; simp [R, Ne.symm hj]
    exact fun h => (h (Finset.mem_univ _)).elim
  rw [←hev]
  exact he z hz hq c

/-- A nonzero maximal minor imposes k independent linear constraints
on each of m rows. Only the minors need homogeneous linear formulas. -/
theorem minor_obstruction (A : B.X → Matrix (Fin k) (Fin n) ℂ)
    (hA : ∀ q : Fin k → Fin n, ∃ d : Vec B.n, ∀ z : B.X,
      ((A z).submatrix id q).det = d ⬝ᵥ B.M.rep z)
    (hd : sdim Y < (k * m : ℕ)) :
    ∃ p : Pol m n, p ≠ 0 ∧ ∀ (v : Rows m n) z, z ∈ (Y : Set B.X) →
      (∃ q : Fin k → Fin n, ((A z).submatrix id q).det ≠ 0) →
      (∀ i, (A z).mulVec (fun j => v (i, j)) = 0) → MvPolynomial.eval v p = 0 := by
  choose d hd' using hA
  choose p hp he using minor_chart A d hd' hd
  refine ⟨∏ q, p q, Finset.prod_ne_zero_iff.mpr (fun q _ => hp q), ?_⟩
  rintro v z hz ⟨q, hq⟩ hv
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ q) (he q v z hz hq hv)

end
end ZilberPink.Coordinates.LinearDegree
