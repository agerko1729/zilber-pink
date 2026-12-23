import ZilberPink.CodimensionTestPiece

/-!
# Choosing simultaneous sections of countable algebraic families
-/

/-!
## Slicing a dense family at unchanged generic orbit dimension

Let positive-dimensional subvarieties fill a Zariski dense subset
of an irreducible input. On a smaller input of the same generic
orbit dimension, their intersections still fill a dense subset.
Each intersection used in this assertion has codimension at most
one in a member of the original family.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Set GenericSlice
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
variable {Y : Subvariety B.X} {A : Set (Subvariety B.X)}
local notation "S" => whole B.X

theorem dense_preimage_piece (P : SmoothPiece B Y) {H : Set B.X} (hs : H ⊆ (Y : Set B.X))
    (hd : (Y : Set B.X) ⊆ closure H) : Dense (P.val ⁻¹' H) := by
  intro x
  refine mem_closure_iff.mpr fun O ho hx => ?_
  obtain ⟨T, ht, he⟩ := P.embedding.isInducing.isOpen_iff.mp ho
  have hv := P.range_val.subset (mem_range_self x)
  obtain ⟨y, ⟨hy, hy'⟩, hyH⟩ := mem_closure_iff.mp (hd hv.2) _ (P.isOpen.inter ht) ⟨hv.1, he.ge hx⟩
  obtain ⟨z, rfl⟩ := P.range_val.ge ⟨hy, hs hyH⟩
  exact ⟨z, he.le hy', hyH⟩

theorem lift_on_piece (P : SmoothPiece B Y) {Z : Subvariety B.X} (hz : Z ≤ Y)
    {x : P.B.X} (hx : P.val x ∈ (Z : Set B.X)) :
    ∃ W : Subvariety P.B.X, P.regular.imageClosure W = Z ∧ x ∈ (W : Set P.B.X) := by
  have h := Graph.image_inside P.embedding P.locallyClosed isClosed_univ
  rw [image_univ, P.closure_range] at h
  obtain ⟨W, _, hw⟩ := h.ge (show (Z : Set B.X) ∈ _ from
    ⟨⟨Z.isIrreducible, Z.isClosed, hz⟩, P.val x, hx, mem_range_self x⟩)
  have he : P.regular.imageClosure W = Z := SetLike.coe_injective hw
  refine ⟨W, he, ?_⟩
  rw [← Graph.preimage_closure_image P.embedding W.isClosed]
  change P.val x ∈ (P.regular.imageClosure W : Set B.X)
  rwa [he]

private def sweptBy (A : Set (Subvariety B.X)) (g : B.X → Line) : Set B.X :=
  {x | ∃ W ∈ A, x ∈ (W : Set B.X) ∧ ¬ (g '' (W : Set B.X)).Subsingleton}

include V in
private theorem exists_dense_coordinate {j : Fin B.n} (hj : ∀ x, B.M.rep x j ≠ 0)
    (hp : ∀ W ∈ A, 0 < sdim W) (hd : Dense (locus A)) :
    ∃ i, Dense (sweptBy A (CodimensionTest.chartCoord B i j)) := by
  let g := fun i => CodimensionTest.chartCoord B i j
  by_contra! hn
  let F := fun i => closure (sweptBy A (g i))
  have hsub : locus A ⊆ ⋃ i, F i := by
    intro x hx
    obtain ⟨W, hw, hxW⟩ := mem_iUnion₂.mp hx
    have he : ∃ i, ¬ (g i '' (W : Set B.X)).Subsingleton := by
      by_contra! ht
      have h : W ≤ point x := fun y hy => CodimensionTest.chart_separates hj y x
        (fun i => ht i (mem_image_of_mem _ hy) (mem_image_of_mem _ hxW))
      exact (hp W hw).not_ge (((sdim_strictMono B.smooth.1).monotone h).trans_eq (B.point_dim x))
    obtain ⟨i, hi⟩ := he
    exact mem_iUnion.mpr ⟨i, subset_closure ⟨W, hw, hxW, hi⟩⟩
  obtain ⟨z, hz, _⟩ := V.exists_max_outside_countable (range F) (countable_range F) (by
    rintro _ ⟨i, rfl⟩
    exact ⟨isClosed_closure, fun h => hn i (dense_iff_closure_eq.mpr h)⟩)
  obtain ⟨i, hi⟩ := mem_iUnion.mp
    (closure_minimal hsub (isClosed_iUnion_of_finite (fun _ => isClosed_closure)) (hd z))
  exact hz ⟨_, ⟨i, rfl⟩, hi⟩

private def slicePoints (A : Set (Subvariety B.X)) (C : Subvariety B.X) : Set B.X :=
  {x ∈ (C : Set B.X) | ∃ W ∈ A, ∃ T ≤ C, T ≤ W ∧ x ∈ (T : Set B.X) ∧ sdim W ≤ sdim T + 1}

private theorem slice_of_dense_coordinate {f : B.X → Line}
    (hf : B.M.RegularInCharts (AffineLine.model ∅) f) (hs : Dense (sweptBy A f)) :
    ∃ C : Subvariety B.X, sdim C < sdim S ∧ V.data.a C = V.data.a S ∧
      (C : Set B.X) ⊆ closure (slicePoints A C) := by
  letI := B.M.noetherian
  letI := (AffineLine.model ∅).t1
  have hw : Swept f (sweptBy A f) := by
    rintro x ⟨W, ha, hx, hn⟩
    exact ⟨W, hx, fun _ h => ⟨W, ha, h, hn⟩, hn⟩
  obtain ⟨_, W, _, _, hn⟩ := hs.nonempty
  have hv : ¬ (range f).Subsingleton := fun h =>
    hn (fun _ hx _ hy => h (image_subset_range _ _ hx) (image_subset_range _ _ hy))
  obtain ⟨t, ht, C, hC, hd, ha⟩ := CodimensionTest.exists_slice V hf hv (countable_exceptions hf hs hw)
  have hcl : f ⁻¹' {t} ⊆ closure (sweptBy A f ∩ f ⁻¹' {t}) := not_not.mp ht
  obtain ⟨E, hE, hCE, hcov⟩ := exists_component_isolation (isClosed_singleton.preimage hf.continuous) hC
  have hsub : sweptBy A f ∩ f ⁻¹' {t} ⊆ closure (slicePoints A C) ∪ E := by
    rintro x ⟨⟨Z, hZ, hxZ, _⟩, hxt⟩
    by_cases he : x ∈ E
    · exact Or.inr he
    obtain ⟨T, hT, hxT⟩ := exists_maximal_inside (hf.closed_fiberIn Z t)
      (show point x ∈ inside (ProjectiveModel.fiberIn f Z t) from singleton_subset_iff.mpr ⟨hxZ, hxt⟩)
    have hle : T ≤ C := by
      by_contra hh
      obtain ⟨y, hy, hy₁, hy₂⟩ := T.isIrreducible.2 _ _ C.isClosed.isOpen_compl hE.isOpen_compl
        (not_subset.mp hh) ⟨x, hxT rfl, he⟩
      exact (hcov (hT.1 hy).2).elim hy₁ hy₂
    have hl := hf.fiber_dim hT
    have hu := (sdim_strictMono (AffineLine.smooth ∅).1).monotone (le_whole (hf.imageClosure Z))
    rw [AffineLine.sdim_whole] at hu
    exact Or.inl (subset_closure ⟨hle (hxT rfl), Z, hZ, T, hle, fun _ h => (hT.1 h).1, hxT rfl, by omega⟩)
  refine ⟨C, hd, ha, ?_⟩
  by_contra hh
  obtain ⟨x, hx, hx₁, hx₂⟩ := C.isIrreducible.2 _ _ isClosed_closure.isOpen_compl hE.isOpen_compl
    (not_subset.mp hh) (not_subset.mp hCE)
  exact (closure_minimal hsub (isClosed_closure.union hE) (hcl (hC.1 hx))).elim hx₁ hx₂

/-- The family may be uncountable. The input may be singular. -/
theorem exists_dense_slice (hA : ∀ W ∈ A, W ≤ Y ∧ 0 < sdim W)
    (hd : (Y : Set B.X) ⊆ closure (locus A)) :
    ∃ C < Y, V.data.a C = V.data.a Y ∧ (C : Set B.X) ⊆ closure
      {x ∈ (C : Set B.X) | ∃ W ∈ A, ∃ T ≤ C, T ≤ W ∧ x ∈ (T : Set B.X) ∧ sdim W ≤ sdim T + 1} := by
  obtain ⟨P, j, hj⟩ := CodimensionTest.affine_piece B Y
  let U := V.pullback P.regular
  let H := {W : Subvariety P.B.X | P.regular.imageClosure W ∈ A}
  have hp : ∀ W ∈ H, 0 < sdim W := by
    intro W hw
    rw [← CodimensionTest.dim_piece P W]
    exact (hA _ hw).2
  have hle : locus A ⊆ (Y : Set B.X) := by
    intro x hx
    obtain ⟨Z, hz, hxZ⟩ := mem_iUnion₂.mp hx
    exact (hA Z hz).1 hxZ
  have hh : Dense (locus H) := by
    refine (dense_preimage_piece P hle hd).mono ?_
    intro x hx
    obtain ⟨Z, hz, hxZ⟩ := mem_iUnion₂.mp hx
    obtain ⟨W, he, hw⟩ := lift_on_piece P (hA Z hz).1 hxZ
    exact mem_iUnion₂.mpr ⟨W, show P.regular.imageClosure W ∈ A from he.symm ▸ hz, hw⟩
  obtain ⟨i, hi⟩ := exists_dense_coordinate U hj hp hh
  obtain ⟨D, hdim, ha, hD⟩ := slice_of_dense_coordinate U (CodimensionTest.regular_coord hj i) hi
  let C := P.regular.imageClosure D
  have hmono : Monotone P.regular.imageClosure := fun _ _ h => closure_mono (image_mono h)
  have hCY : C ≤ Y := (hmono (le_whole D)).trans_eq P.image_of_whole
  rw [P.dimension_of_whole, ← CodimensionTest.dim_piece P D] at hdim
  refine ⟨C, lt_of_le_of_ne hCY (ne_of_apply_ne _ hdim.ne), ?_, ?_⟩
  · rwa [(V.pullback_ranks P.regular B.smooth D).2,
      (V.pullback_ranks P.regular B.smooth _).2, P.image_of_whole] at ha
  have hmap : MapsTo P.val (slicePoints H D) (slicePoints A C) := by
    rintro x ⟨hx, W, hw, T, htd, htw, ht, hwt⟩
    exact ⟨subset_closure (mem_image_of_mem _ hx), P.regular.imageClosure W, hw,
      P.regular.imageClosure T, hmono htd, hmono htw, subset_closure (mem_image_of_mem _ ht),
      by rwa [CodimensionTest.dim_piece, CodimensionTest.dim_piece]⟩
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨x, hx, rfl⟩
  exact map_mem_closure P.regular.continuous (hD hx) hmap

end
end ZilberPink.Coordinates.OrbitLoss

/-!
## Common sections for countably many algebraic subvarieties

On an affine chart take successive fibers of coordinate functions.
Avoid the constant values on all the designated subvarieties and
their successive fiber components. At a given dimension only
finitely many cuts are needed. Every member of that dimension is
met and every designated subvariety has the expected dimension
bound along every cut.
-/

namespace ZilberPink.Coordinates.CommonCuts

open Set GenericSlice
noncomputable section
variable {B : ModelObj}
local notation "Var" => Subvariety B.X

private theorem choose_value {f : B.X → Line}
    (hf : B.M.RegularInCharts (AffineLine.model ∅) f) {A : Set Var} (hc : A.Countable) :
    ∃ t, ∀ W ∈ A, t ∈ f '' (W : Set B.X) ↔ ¬ (f '' (W : Set B.X)).Subsingleton := by
  letI := (AffineLine.model ∅).t1
  let D := fun W : Var => {t | ¬ (t ∈ f '' (W : Set B.X) ↔ ¬ (f '' (W : Set B.X)).Subsingleton)}
  have hd (W : Var) : (D W).Finite := by
    by_cases he : (f '' (W : Set B.X)).Subsingleton
    · exact he.finite.subset fun t ht => by_contra fun hn => ht (iff_of_false hn (not_not.mpr he))
    rcases hf.finite_or_cofinite_image (AffineLine.sdim_whole ∅).le W.isClosed with h | h
    · exfalso
      letI := h.to_subtype
      obtain ⟨t, ht⟩ := Cover.one_member W.isIrreducible (fun t : f '' (W : Set B.X) => f ⁻¹' {t.val})
        (fun _ => isClosed_singleton.preimage hf.continuous)
        (fun x hx => ⟨⟨f x, mem_image_of_mem _ hx⟩, rfl⟩)
      apply he
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (show f x = t.val from ht hx).trans (show f y = t.val from ht hy).symm
    exact h.subset fun t ht hu => ht (iff_of_true hu he)
  have hu : ¬ univ ⊆ ⋃ W ∈ A, D W := by
    intro h
    have hi : Function.Injective (fun t : ℝ => AffineLine.of (F := ∅) (t : ℂ) (by simp)) :=
      fun _ _ he => Complex.ofReal_injective (congrArg AffineLine.coord he)
    exact not_countable_univ (α := ℝ) (((hc.biUnion fun W _ => (hd W).countable).mono h).preimage hi)
  obtain ⟨t, _, ht⟩ := not_subset.mp hu
  exact ⟨t, fun W hw => by_contra fun h => ht (mem_iUnion₂.mpr ⟨W, hw, h⟩)⟩

private def components (W : Var) (U : Set B.X) := maximalMembers (inside ((W : Set B.X) ∩ U))

private def Cuts (A : Set Var) (m : ℕ) (D : Set B.X) : Prop :=
  IsClosed D ∧
    (∀ W ∈ A, ∀ T ≤ W, (T : Set B.X) ⊆ D → sdim T + m ≤ sdim W) ∧
    (∀ (Y : Var) (x : B.X), x ∈ (Y : Set B.X) → x ∈ D →
      ∃ T ≤ Y, (T : Set B.X) ⊆ D ∧ x ∈ (T : Set B.X) ∧ sdim Y ≤ sdim T + m)

private def Covers (A : Set Var) (m : ℕ) : Prop :=
  ∃ F : Set (Set B.X), F.Finite ∧ (∀ D ∈ F, Cuts A m D) ∧
    ∀ W ∈ A, sdim W = m → ∃ D ∈ F, ((W : Set B.X) ∩ D).Nonempty

private theorem one_step {m : ℕ} (ih : ∀ A : Set Var, A.Countable → Covers A m)
    {A : Set Var} (hc : A.Countable) {f : B.X → Line}
    (hf : B.M.RegularInCharts (AffineLine.model ∅) f) :
    ∃ F : Set (Set B.X), F.Finite ∧ (∀ D ∈ F, Cuts A (m+1) D) ∧
      ∀ W ∈ A, sdim W = ↑(m+1) → ¬ (f '' (W : Set B.X)).Subsingleton →
        ∃ D ∈ F, ((W : Set B.X) ∩ D).Nonempty := by
  letI := B.M.noetherian
  letI := (AffineLine.model ∅).t1
  obtain ⟨t, ht⟩ := choose_value hf hc
  let U := f ⁻¹' {t}
  have hu : IsClosed U := isClosed_singleton.preimage hf.continuous
  let H := ⋃ W ∈ A, components W U
  have hH : H.Countable := hc.biUnion fun W _ => (finite_maximalMembers_inside (W.isClosed.inter hu)).countable
  have hlow (W Z : Var) (hz : Z ∈ components W U) : sdim W ≤ sdim Z + 1 := by
    have hb := hf.fiber_dim (Y := W) (t := t) hz
    have he := (sdim_strictMono (AffineLine.smooth ∅).1).monotone (le_whole (hf.imageClosure W))
    rw [AffineLine.sdim_whole] at he
    omega
  have hupp (W : Var) (hw : W ∈ A) (Z : Var) (hz : Z ∈ components W U) : sdim Z < sdim W := by
    apply sdim_strictMono B.smooth.1 (lt_of_le_of_ne (hz.1.trans inter_subset_left) ?_)
    intro he
    obtain ⟨z, hz'⟩ := Z.isIrreducible.1
    apply (ht W hw).mp ⟨z, (hz.1 hz').1, (hz.1 hz').2⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (show f x = t from (hz.1 (he.ge hx)).2).trans (show f y = t from (hz.1 (he.ge hy)).2).symm
  obtain ⟨F, hF, hcut, hmeet⟩ := ih H hH
  refine ⟨(fun D => U ∩ D) '' F, hF.image _, ?_, ?_⟩
  · rintro _ ⟨D, hd, rfl⟩
    obtain ⟨hD, hb, hl⟩ := hcut D hd
    refine ⟨hu.inter hD, ?_, ?_⟩
    · intro W hw T htw hT
      obtain ⟨Z, hz, he⟩ := exists_maximal_inside (W.isClosed.inter hu)
        (show T ∈ inside _ from subset_inter htw (hT.trans inter_subset_left))
      have h₁ := hupp W hw Z hz
      have h₂ := hb Z (mem_iUnion₂.mpr ⟨W, hw, hz⟩) T he (hT.trans inter_subset_right)
      omega
    rintro Y x hx hxd
    obtain ⟨Z, hz, he⟩ := exists_maximal_inside (Y.isClosed.inter hu)
      (show point x ∈ inside _ from singleton_subset_iff.mpr ⟨hx, hxd.1⟩)
    obtain ⟨T, htz, htD, hxt, hdim⟩ := hl Z x (he rfl) hxd.2
    have h₁ := hlow Y Z hz
    exact ⟨T, fun _ h => (hz.1 (htz h)).1, fun _ h => ⟨(hz.1 (htz h)).2, htD h⟩, hxt, by omega⟩
  intro W hw hd hn
  obtain ⟨x, hx, hxt⟩ := (ht W hw).mpr hn
  obtain ⟨Z, hz, _⟩ := exists_maximal_inside (W.isClosed.inter hu)
    (show point x ∈ inside _ from singleton_subset_iff.mpr ⟨hx, hxt⟩)
  have h₁ := hlow W Z hz
  have h₂ := hupp W hw Z hz
  obtain ⟨D, hD, y, hy, hyD⟩ := hmeet Z (mem_iUnion₂.mpr ⟨W, hw, hz⟩) (by omega)
  exact ⟨U ∩ D, mem_image_of_mem _ hD, y, (hz.1 hy).1, (hz.1 hy).2, hyD⟩

private theorem affine {j : Fin B.n} (hj : ∀ x, B.M.rep x j ≠ 0) (m : ℕ) :
    ∀ A : Set Var, A.Countable → Covers A m := by
  induction m with
  | zero =>
    intro A _
    refine ⟨{univ}, finite_singleton _, ?_, fun W _ _ => ⟨univ, rfl, ?_⟩⟩
    · rintro _ rfl
      refine ⟨isClosed_univ, fun _ _ _ h _ => ?_, fun Y x hx _ => ⟨Y, le_rfl, subset_univ _, hx, by omega⟩⟩
      simpa using (sdim_strictMono B.smooth.1).monotone h
    rw [inter_univ]
    exact W.isIrreducible.1
  | succ m ih =>
    intro A hc
    choose F hF hcut hmeet using fun i => one_step ih hc (CodimensionTest.regular_coord hj i)
    refine ⟨⋃ i, F i, finite_iUnion hF, ?_, ?_⟩
    · intro D hd
      obtain ⟨i, hi⟩ := mem_iUnion.mp hd
      exact hcut i D hi
    intro W hw hd
    have hg : ∃ i, ¬ (CodimensionTest.chartCoord B i j '' (W : Set B.X)).Subsingleton := by
      by_contra! he
      obtain ⟨x, hx⟩ := W.isIrreducible.1
      have hl : W ≤ point x := fun y hy => CodimensionTest.chart_separates hj y x
        (fun i => he i (mem_image_of_mem _ hy) (mem_image_of_mem _ hx))
      have hb := ((sdim_strictMono B.smooth.1).monotone hl).trans_eq (B.point_dim x)
      omega
    obtain ⟨i, hi⟩ := hg
    obtain ⟨D, hD, hnon⟩ := hmeet i W hw hd hi
    exact ⟨D, mem_iUnion.mpr ⟨i, hD⟩, hnon⟩

/-- The section meets `W` at `x` and has the complementary
dimension in `Y`. At that point it satisfies the dimension
bound for every competitor in `A`. -/
structure Section (A : Set Var) (Y W T : Var) (x : B.X) : Prop where
  le_input : T ≤ Y
  mem_section : x ∈ (T : Set B.X)
  mem_member : x ∈ (W : Set B.X)
  dim : sdim T + sdim W = sdim Y
  bound : ∀ Z ∈ A, ∀ R ≤ T, R ≤ Z → x ∈ (R : Set B.X) → sdim R + sdim W ≤ sdim Z

private theorem affine_sections {j : Fin B.n} (hj : ∀ x, B.M.rep x j ≠ 0) {A : Set Var}
    (hc : A.Countable) (Y : Var) (m : ℕ) :
    ∃ F : Set Var, F.Finite ∧ ∀ W ∈ A, W ≤ Y → sdim W = m →
      ∃ T ∈ F, ∃ x, Section A Y W T x := by
  letI := B.M.noetherian
  obtain ⟨H, hf, hcut, hmeet⟩ := affine hj m (insert Y A) (hc.insert Y)
  let F := ⋃ D ∈ H, components Y D
  have hF : F.Finite := hf.biUnion fun D hd => finite_maximalMembers_inside (Y.isClosed.inter (hcut D hd).1)
  refine ⟨F, hF, fun W hw hwy hdim => ?_⟩
  obtain ⟨D, hd, x, hx, hxD⟩ := hmeet W (mem_insert_of_mem _ hw) hdim
  obtain ⟨hD, hu, hl⟩ := hcut D hd
  obtain ⟨R, hr, hrD, hxR, hb⟩ := hl Y x (hwy hx) hxD
  obtain ⟨T, ht, hrt⟩ := exists_maximal_inside (Y.isClosed.inter hD)
    (show R ∈ inside _ from subset_inter hr hrD)
  have hty : T ≤ Y := ht.1.trans inter_subset_left
  have htD : (T : Set B.X) ⊆ D := ht.1.trans inter_subset_right
  have h₁ := (sdim_strictMono B.smooth.1).monotone hrt
  have h₂ := hu Y (mem_insert _ _) T hty htD
  refine ⟨T, mem_iUnion₂.mpr ⟨D, hd, ht⟩, x, hty, hrt hxR, hx, by omega, ?_⟩
  intro Z hz R hrt' hrz _
  rw [hdim]
  exact hu Z (mem_insert_of_mem _ hz) R hrz (Subset.trans hrt' htD)

private theorem le_of_image_le (P : SmoothPiece B (whole B.X)) {R T : Subvariety P.B.X}
    (h : P.regular.imageClosure R ≤ P.regular.imageClosure T) : R ≤ T := by
  intro x hx
  change x ∈ (T : Set P.B.X)
  rw [← Graph.preimage_closure_image P.embedding T.isClosed]
  exact h (subset_closure (mem_image_of_mem _ hx))

private theorem chart_sections (j : Fin B.n) {A : Set Var} (hc : A.Countable) (Y : Var) (m : ℕ) :
    ∃ F : Set Var, F.Finite ∧ ∀ W ∈ A, W ≤ Y → sdim W = m →
      (∃ x ∈ (W : Set B.X), B.M.rep x j ≠ 0) → ∃ T ∈ F, ∃ x, Section A Y W T x := by
  let U := {x | B.M.rep x j ≠ 0}
  by_cases hy : ((Y : Set B.X) ∩ U).Nonempty
  swap
  · exact ⟨∅, finite_empty, fun _ _ hw _ ⟨x, hx, hj⟩ => (hy ⟨x, hw hx, hj⟩).elim⟩
  obtain ⟨z, hz, hzU⟩ := hy
  have ho : IsOpen U := B.M.isOpen_chartDomain j
  letI := B.irreducible_openPart ho ⟨z, hzU⟩
  let P : SmoothPiece B (whole B.X) :=
    ⟨B.openPart ho, Subtype.val, (B.M.sameCoordinates_restrictOpen ho).regular,
      Topology.IsEmbedding.subtypeVal, U, ho, Subtype.range_val.trans (inter_univ _).symm⟩
  have hj : ∀ x : P.B.X, P.B.M.rep x j ≠ 0 := fun x => x.property
  have hi : Function.Injective P.regular.imageClosure :=
    fun _ _ h => le_antisymm (le_of_image_le P h.le) (le_of_image_le P h.ge)
  obtain ⟨C, heC, _⟩ := OrbitLoss.lift_on_piece P (le_whole Y) (x := ⟨z, hzU⟩) hz
  let H := P.regular.imageClosure ⁻¹' A
  obtain ⟨F, hF, hh⟩ := affine_sections (B := P.B) hj (hc.preimage hi) C m
  refine ⟨P.regular.imageClosure '' F, hF.image _, ?_⟩
  rintro W hw hwy hdim ⟨x, hx, hxU⟩
  obtain ⟨D, heD, _⟩ := OrbitLoss.lift_on_piece P (le_whole W) (x := ⟨x, hxU⟩) hx
  have hd : D ∈ H := show P.regular.imageClosure D ∈ A from heD.symm ▸ hw
  have hdc := le_of_image_le P (heD.le.trans (hwy.trans heC.ge))
  obtain ⟨T, ht, t, hs⟩ := hh D hd hdc (by rwa [← CodimensionTest.dim_piece P D, heD])
  refine ⟨P.regular.imageClosure T, mem_image_of_mem _ ht, P.val t, ?_,
    subset_closure (mem_image_of_mem _ hs.mem_section), ?_, ?_, ?_⟩
  · rw [← heC]
    exact closure_mono (image_mono hs.le_input)
  · rw [← heD]
    exact subset_closure (mem_image_of_mem _ hs.mem_member)
  · rw [← heD, ← heC, CodimensionTest.dim_piece, CodimensionTest.dim_piece, CodimensionTest.dim_piece]
    exact hs.dim
  intro Z hZ R hrt hrz htR
  obtain ⟨R', heR, ht'⟩ := OrbitLoss.lift_on_piece P (le_whole R) htR
  obtain ⟨Z', heZ, _⟩ := OrbitLoss.lift_on_piece P (le_whole Z) (hrz htR)
  have hz' : Z' ∈ H := show P.regular.imageClosure Z' ∈ A from heZ.symm ▸ hZ
  rw [← heR, ← heZ, ← heD, CodimensionTest.dim_piece, CodimensionTest.dim_piece, CodimensionTest.dim_piece]
  exact hs.bound Z' hz' R' (le_of_image_le P (heR.le.trans hrt))
    (le_of_image_le P (heR.le.trans (hrz.trans heZ.ge))) ht'

/-- Sections for all members in the input, simultaneously in every
codimension. The cuts can use transcendental parameters. -/
theorem exists_sections {A : Set Var} (hc : A.Countable) (Y : Var) :
    ∃ F : Set Var, F.Finite ∧ ∀ W ∈ A, W ≤ Y → ∃ T ∈ F, ∃ x, Section A Y W T x := by
  let I := Fin B.n × Fin ((sdim Y).toNat + 1)
  choose F hF hsec using fun i : I => chart_sections i.1 hc Y i.2.val
  refine ⟨⋃ i, F i, finite_iUnion hF, fun W hw hwy => ?_⟩
  have he := (sdim_strictMono B.smooth.1).monotone hwy
  have hp : 0 ≤ sdim W := Int.natCast_nonneg _
  obtain ⟨x, hx⟩ := W.isIrreducible.1
  obtain ⟨j, hj⟩ : ∃ j, B.M.rep x j ≠ 0 := by
    by_contra! h
    exact B.M.nonzero x (funext h)
  let i : I := (j, ⟨(sdim W).toNat, by omega⟩)
  obtain ⟨T, ht, hs⟩ := hsec i W hw hwy (Int.toNat_of_nonneg hp).symm ⟨x, hx, hj⟩
  exact ⟨T, mem_iUnion.mpr ⟨i, ht⟩, hs⟩

end
end ZilberPink.Coordinates.CommonCuts
