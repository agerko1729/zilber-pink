import ZilberPink.ClosedAtypicalComponents
import ZilberPink.TernaryHeight.Projector
import ZilberPink.BKUFieldSpecials

/-!
# Uniform rational comparisons on a closed correspondence
-/

/-! A countable cover by images of closed subvarieties has a finite subcover. -/

namespace ZilberPink.Coordinates.TernaryHeight

open Set TopologicalSpace
noncomputable section

variable {A B : ModelObj} {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f)
    {S : Set (Subvariety B.X)} (hc : S.Countable)

include hf hc in
/-- Intersect with the inverse image first, so the image closures lie in Y. -/
private theorem covers_open {Y : Subvariety A.X} (h : (Y : Set A.X) ⊆ f '' locus S) :
    ∃ Z ∈ S, ∃ U : Set A.X, IsOpen U ∧ ((Y : Set A.X) ∩ U).Nonempty ∧
      (Y : Set A.X) ∩ U ⊆ f '' (Z : Set B.X) := by
  letI := B.M.noetherian
  letI := B.M.t1
  let D := fun Z : Subvariety B.X => (Z : Set B.X) ∩ f ⁻¹' (Y : Set A.X)
  have hd (Z : Subvariety B.X) : IsClosed (D Z) := Z.isClosed.inter (Y.isClosed.preimage hf.continuous)
  let T := ⋃ Z ∈ S, maximalMembers (inside (D Z))
  have ht : T.Countable := hc.biUnion fun Z _ => (finite_maximalMembers_inside (hd Z)).countable
  have hu : (Y : Set A.X) ⊆ locus (hf.imageClosure '' T) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := h hx
    obtain ⟨Z, hZ, hy⟩ := mem_iUnion₂.mp hy
    have hm : (ZilberPink.point y : Set B.X) ⊆ D Z := singleton_subset_iff.mpr ⟨hy, hx⟩
    obtain ⟨W, hW, hw⟩ := exists_maximal_inside (hd Z) hm
    exact mem_iUnion₂.mpr ⟨hf.imageClosure W, ⟨W, mem_iUnion₂.mpr ⟨Z, hZ, hW⟩, rfl⟩,
      subset_closure (mem_image_of_mem f (hw (mem_singleton y)))⟩
  obtain ⟨_, ⟨W, hW, rfl⟩, hle⟩ := covered_by_one A (ht.image hf.imageClosure) hu
  obtain ⟨Z, hZ, hw⟩ := mem_iUnion₂.mp hW
  have he : hf.imageClosure W = Y :=
    le_antisymm (closure_minimal (image_subset_iff.mpr (hw.1.trans inter_subset_right)) Y.isClosed) hle
  obtain ⟨U, ho, hn, hs⟩ := hf.exists_open_in_image W
  rw [he] at hn hs
  exact ⟨Z, hZ, U, ho, hn, hs.trans (image_mono (hw.1.trans inter_subset_left))⟩

include hf hc in
theorem finite_image_cover (Y : Subvariety A.X) (h : (Y : Set A.X) ⊆ f '' locus S) :
    ∃ T ⊆ S, T.Finite ∧ (Y : Set A.X) ⊆ f '' locus T := by
  classical
  letI := A.M.noetherian
  letI := A.M.t1
  letI : WellFoundedLT (Subvariety A.X) :=
    StrictMono.wellFoundedLT (f := fun Z : Subvariety A.X => (⟨Z, Z.isClosed⟩ : Closeds A.X))
      (fun _ _ ht => ht)
  induction Y using (wellFounded_lt (α := Subvariety A.X)).induction with
  | h Y ih =>
    obtain ⟨Z, hZ, U, ho, ⟨x, hx, hux⟩, hs⟩ := covers_open hf hc h
    let D := (Y : Set A.X) \ U
    have hd : IsClosed D := Y.isClosed.inter ho.isClosed_compl
    let R := maximalMembers (inside D)
    have hr : R.Finite := finite_maximalMembers_inside hd
    have hh (W : R) : W.val < Y :=
      lt_of_le_of_ne (W.property.1.trans diff_subset) (fun e => (W.property.1 (e.symm ▸ hx)).2 hux)
    choose T hT ht hm using fun W : R => ih W.val (hh W) (Subset.trans (hh W).le h)
    letI := hr.to_subtype
    refine ⟨insert Z (⋃ W, T W), insert_subset hZ (iUnion_subset hT), (finite_iUnion ht).insert Z, ?_⟩
    intro y hy
    by_cases hu : y ∈ U
    · obtain ⟨z, hz, rfl⟩ := hs ⟨hy, hu⟩
      exact ⟨z, mem_iUnion₂.mpr ⟨Z, mem_insert .., hz⟩, rfl⟩
    have hy' : (ZilberPink.point y : Set A.X) ⊆ D := singleton_subset_iff.mpr ⟨hy, hu⟩
    obtain ⟨W, hW, hw⟩ := exists_maximal_inside hd hy'
    obtain ⟨z, hz, rfl⟩ := hm ⟨W, hW⟩ (hw (mem_singleton y))
    obtain ⟨F, hF, hz⟩ := mem_iUnion₂.mp hz
    exact ⟨z, mem_iUnion₂.mpr ⟨F, mem_insert_of_mem _ (mem_iUnion.mpr ⟨⟨W, hW⟩, hF⟩), hz⟩, rfl⟩

end
end ZilberPink.Coordinates.TernaryHeight

/-!
## Rational Hodge identifications on a special subvariety

On enlarging a point without increasing its group dimension,
each identification there gives one in every fiber. The two
changes of marking are integral in both directions.
-/

namespace ZilberPink.Coordinates.TernaryHeight

open Set HodgeSum
noncomputable section
variable {A B : ModelObj} {r b : ℕ} {e : RationalChange r}

private theorem match_of_max (V W : Variation A.M r) (hw : V.weight = W.weight)
    {Y : Subvariety A.X} {x z : A.X} (hx : x ∈ (Y : Set A.X)) (hz : z ∈ (Y : Set A.X))
    (hm : (V.directSum W hw).dimPointLie z = (V.directSum W hw).data.g Y)
    (he : e.TorusMatch V.weight V.label (V.H z z) W.weight W.label (W.H z z)) (hb : e.Cleared b) :
    ∃ a : RationalChange r, a.Cleared b ∧ a.TorusMatch V.weight V.label (V.H x x) W.weight W.label (W.H x x) := by
  let U := V.directSum W hw
  obtain ⟨γ, _, hg⟩ := U.groupPath_to_maximal_smooth A.smooth hx hz hm
  have ht : e.TorusMatch V.weight V.label (V.transportedFrame γ).val
      W.weight W.label (W.transportedFrame γ).val := by
    intro t ht
    have hh : torusOperator U.weight U.label (U.transportedFrame γ).val t ∈ U.markedGroup z z := by
      apply image_subset_iff.mpr hg
      rw [← U.pointGroup_transportedFrame γ]
      exact torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ (U.transportedFrame γ).property ht)
    change torusOperator V.weight (Fin.append V.label W.label) ((V.directSum W hw).transportedFrame γ).val t ∈
      pointGroup V.weight (Fin.append V.label W.label) (block (V.H z z) (W.H z z)) at hh
    rw [V.directSum_transportedFrame, torus_block _ _ _ (V.transportedFrame γ).property
      (W.transportedFrame γ).property] at hh
    rw [← hw] at he ⊢
    exact e.intertwines_joint_group (V.polarized _ _ (V.covers z)).basis (W.polarized _ _ (W.covers z)).basis he hh
  have hv := RationalChange.Cleared.of_integral (V.transportChange_integral γ)
  have hu := RationalChange.Cleared.of_integral (W.transportChange_integral γ)
  exact ⟨_, by simpa only [one_mul, mul_one] using (hu.inv.mul hb).mul hv,
    ((W.torusMatch_transport γ).inv.mul ht).mul (V.torusMatch_transport γ)⟩

variable (V : Variation A.M r) (W : Variation B.M r) (hw : V.weight = W.weight)

theorem special_of_match {z : (A.product B).X}
    (he : e.TorusMatch V.weight V.label (V.H z.fst z.fst) W.weight W.label (W.H z.snd z.snd)) (hb : e.Cleared b) :
    ∃ Y : Subvariety (A.product B).X, Y ∈ (V.productSum W hw.symm).data.special ∧
      z ∈ (Y : Set (A.product B).X) ∧
      ∀ x ∈ (Y : Set (A.product B).X), ∃ a : RationalChange r, a.Cleared b ∧
        a.TorusMatch V.weight V.label (V.H x.fst x.fst) W.weight W.label (W.H x.snd x.snd) := by
  let C := A.product B
  let U : Variation C.M (r+r) := V.productSum W hw.symm
  letI := C.M.t1
  obtain ⟨Y, hY, hz, hm⟩ := U.exists_special_above C.smooth.1 (ZilberPink.point z)
  have hp := hz (mem_singleton z)
  have hd : U.dimPointLie z = U.data.g Y := (Legendre.CM.maximal_at_singleton U z).trans hm.symm
  refine ⟨Y, hY, hp, fun x hx => ?_⟩
  obtain ⟨a, ha, ht⟩ := match_of_max (A := C) (W.pullback (A.M.regular_snd B.M))
    (V.pullback (A.M.regular_fst B.M)) hw.symm hx hp hd he.inv hb.inv
  exact ⟨a⁻¹, ha.inv, ht.inv⟩

end
end ZilberPink.Coordinates.TernaryHeight

/-!
## Dominant correspondences and enlargement at unchanged orbit dimension

No arithmetic hypotheses are needed on the models or on special
subvarieties. A rational identification propagates from a point
of maximal orbit dimension using integral transports in both factors.
-/

namespace ZilberPink.Coordinates.TernaryHeight

open Set HodgeSum
noncomputable section
variable {A B : ModelObj} {r : ℕ} (V : Variation A.M r) (W : Variation B.M r) (hw : V.weight = W.weight)

include hw in
theorem dominant_matches
    (hm : ∀ x : A.X, ∃ (y : B.X) (e : RationalChange r),
      e.TorusMatch V.weight V.label (V.H x x) W.weight W.label (W.H y y)) (Y : Subvariety A.X) :
    ∃ Z : Subvariety (A.product B).X, (A.M.regular_fst B.M).imageClosure Z = Y ∧
      ∀ z ∈ (Z : Set (A.product B).X), ∃ e : RationalChange r,
        e.TorusMatch V.weight V.label (V.H z.fst z.fst) W.weight W.label (W.H z.snd z.snd) := by
  let C := A.product B
  let U : Variation C.M (r+r) := V.productSum W hw.symm
  let f : C.X → A.X := ProjectiveModel.Product.fst
  have hf : C.M.RegularInCharts A.M f := A.M.regular_fst B.M
  letI := C.M.noetherian
  letI := C.M.t1
  let D := fun T : Subvariety C.X => (T : Set C.X) ∩ f ⁻¹' (Y : Set A.X)
  have hd (T : Subvariety C.X) : IsClosed (D T) := T.isClosed.inter (Y.isClosed.preimage hf.continuous)
  let F := ⋃ T ∈ U.data.special, maximalMembers (inside (D T))
  let G := {Z ∈ F | hf.imageClosure Z ≠ Y}
  have hF : F.Countable := (U.countable_special_smooth C.smooth (U.closedTransported C.smooth)).biUnion
    fun T _ => (finite_maximalMembers_inside (hd T)).countable
  have hG : G.Countable := hF.mono fun _ h => h.1
  have hn : ¬ (Y : Set A.X) ⊆ locus (hf.imageClosure '' G) := by
    intro h
    obtain ⟨_, ⟨Z, hZ, rfl⟩, hle⟩ := covered_by_one A (hG.image hf.imageClosure) h
    obtain ⟨T, _, ht⟩ := mem_iUnion₂.mp hZ.1
    exact hZ.2 (le_antisymm (closure_minimal (image_subset_iff.mpr (ht.1.trans inter_subset_right)) Y.isClosed) hle)
  obtain ⟨x, hx, hg⟩ := not_subset.mp hn
  obtain ⟨y, e, he⟩ := hm x
  obtain ⟨b, _, hb⟩ := e.exists_cleared
  let z : C.X := ⟨x, y⟩
  obtain ⟨T, hT, hz, ht⟩ := special_of_match V W hw (z := z) he hb
  have hh : (ZilberPink.point z : Set C.X) ⊆ D T := singleton_subset_iff.mpr ⟨hz, hx⟩
  obtain ⟨Z, hZ, hp⟩ := exists_maximal_inside (hd T) hh
  refine ⟨Z, ?_, fun u hu => ?_⟩
  · by_contra h
    have hi : Z ∈ G := ⟨mem_iUnion₂.mpr ⟨T, hT, hZ⟩, h⟩
    exact hg (mem_iUnion₂.mpr ⟨hf.imageClosure Z, mem_image_of_mem _ hi,
      subset_closure (mem_image_of_mem f (hp (mem_singleton z)))⟩)
  obtain ⟨g, _, hu⟩ := ht u (hZ.1 hu).1
  exact ⟨g, hu⟩

theorem bounded_matches_of_orbit_eq {Z T : Subvariety (A.product B).X} (hle : Z ≤ T)
    (ha : (V.productSum W hw.symm).data.a Z = (V.productSum W hw.symm).data.a T)
    (hm : ∀ z ∈ (Z : Set (A.product B).X), ∃ e : RationalChange r,
      e.TorusMatch V.weight V.label (V.H z.fst z.fst) W.weight W.label (W.H z.snd z.snd)) :
    ∃ b : ℕ, 0 < b ∧ ∀ z ∈ (T : Set (A.product B).X), ∃ e : RationalChange r, e.Cleared b ∧
      e.TorusMatch V.weight V.label (V.H z.fst z.fst) W.weight W.label (W.H z.snd z.snd) := by
  let C := A.product B
  let P : Variation C.M r := V.pullback (A.M.regular_fst B.M)
  let Q : Variation C.M r := W.pullback (A.M.regular_snd B.M)
  have hw' : Q.weight = P.weight := hw.symm
  let U := Q.directSum P hw'
  obtain ⟨z, hz, hr⟩ := (U.domain_isGreatest Z).1
  obtain ⟨e, he⟩ := hm z hz
  obtain ⟨b, hb, hd⟩ := e.exists_cleared
  have hg := U.group_of_max_orbit_smooth C.smooth (hle hz) (hr.trans ha)
  refine ⟨b, hb, fun x hx => ?_⟩
  obtain ⟨a, ha, ht⟩ := match_of_max (A := C) Q P hw' hx (hle hz) hg he.inv hd.inv
  exact ⟨a⁻¹, ha.inv, ht.inv⟩

end
end ZilberPink.Coordinates.TernaryHeight

/-!
## A closed arithmetic relation with bounded denominators

The special subvarieties supporting a rational identification
cover the first base by projection. A finite family suffices.
One positive integer clears both directions throughout their union.
-/

namespace ZilberPink.Coordinates.TernaryHeight

open Set
noncomputable section
variable {A B : ModelObj} {r : ℕ}

open MvPolynomial in
private theorem defined_union {S T : Set A.X}
    (hs : Chow.DefinedOverAlgebraics A.M.chow S) (ht : Chow.DefinedOverAlgebraics A.M.chow T) :
    Chow.DefinedOverAlgebraics A.M.chow (S ∪ T) := by
  classical
  obtain ⟨F, hF, rfl⟩ := hs
  obtain ⟨G, hG, rfl⟩ := ht
  refine ⟨F.biUnion (fun f => G.image (f * ·)), ?_, ?_⟩
  · intro p hp
    obtain ⟨f, hf, h⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨⟨i, hi⟩, ha⟩ := hF f hf
    obtain ⟨⟨j, hj⟩, hb⟩ := hG g hg
    refine ⟨⟨i+j, hi.mul hj⟩, ?_⟩
    obtain ⟨u, rfl⟩ := Chow.exists_algebraic_lift ha
    obtain ⟨v, rfl⟩ := Chow.exists_algebraic_lift hb
    rw [← map_mul]
    exact Chow.algebraic_map (u*v)
  ext x
  constructor
  · intro h
    refine ⟨mem_univ _, fun p hp => ?_⟩
    obtain ⟨f, hf, ht⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ht
    rw [eval_mul, mul_eq_zero]
    exact h.imp (fun ha => ha.2 f hf) (fun hb => hb.2 g hg)
  rintro ⟨hx, h⟩
  by_cases hf : ∀ f ∈ F, eval (A.M.chow.rep x) f = 0
  · exact Or.inl ⟨hx, hf⟩
  push Not at hf
  obtain ⟨f, hf, hn⟩ := hf
  refine Or.inr ⟨hx, fun g hg => ?_⟩
  have ht := h (f*g) (Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_image.mpr ⟨g, hg, rfl⟩⟩)
  rw [eval_mul, mul_eq_zero] at ht
  exact ht.resolve_left hn

private theorem bounded_union {P : A.X → RationalChange r → Prop} {F : Set (Subvariety A.X)}
    (hf : F.Finite)
    (h : ∀ Y ∈ F, Chow.DefinedOverAlgebraics A.M.chow (Y : Set A.X) ∧
      ∃ b : ℕ, 0 < b ∧ ∀ x ∈ (Y : Set A.X), ∃ e : RationalChange r, e.Cleared b ∧ P x e) :
    Chow.DefinedOverAlgebraics A.M.chow (locus F) ∧
      ∃ b : ℕ, 0 < b ∧ ∀ x ∈ locus F, ∃ e : RationalChange r, e.Cleared b ∧ P x e := by
  classical
  induction F, hf using Set.Finite.induction_on with
  | empty =>
    rw [show locus (∅ : Set (Subvariety A.X)) = ∅ by simp [locus]]
    refine ⟨⟨{1}, ?_, by simp⟩, 1, one_pos, fun _ hx => hx.elim⟩
    simp only [Finset.mem_singleton, forall_eq]
    refine ⟨⟨0, MvPolynomial.isHomogeneous_one ..⟩, ?_⟩
    simpa only [map_one] using Chow.algebraic_map (1 : MvPolynomial (Fin A.n) (algebraicClosure ℚ ℂ))
  | @insert Y F _ _ ih =>
    obtain ⟨hy, b, hb, hY⟩ := h Y (mem_insert ..)
    obtain ⟨hs, c, hc, hF⟩ := ih (fun _ ht => h _ (mem_insert_of_mem _ ht))
    rw [show locus (insert Y F) = (Y : Set A.X) ∪ locus F from biUnion_insert ..]
    refine ⟨defined_union hy hs, b*c, mul_pos hb hc, ?_⟩
    rintro x (hx | hx)
    · obtain ⟨e, he, hp⟩ := hY x hx
      exact ⟨e, he.dvd (dvd_mul_right b c), hp⟩
    obtain ⟨e, he, hp⟩ := hF x hx
    exact ⟨e, he.dvd (dvd_mul_left c b), hp⟩

theorem bounded_relation (V : Variation A.M r) (W : Variation B.M r) (hw : V.weight = W.weight)
    (hs : (V.productSum W hw.symm).ArithmeticSpecials (B := A.product B))
    (hm : ∀ x : A.X, ∃ (y : B.X) (e : RationalChange r),
      e.TorusMatch V.weight V.label (V.H x x) W.weight W.label (W.H y y)) :
    ∃ (b : ℕ) (S : Set (A.product B).X), 0 < b ∧ IsClosed S ∧
      Chow.DefinedOverAlgebraics (A.product B).M.chow S ∧
      (∀ x : A.X, ∃ y : B.X, ⟨x, y⟩ ∈ S) ∧
      (∀ z ∈ S, ∃ e : RationalChange r, e.Cleared b ∧
        e.TorusMatch V.weight V.label (V.H z.fst z.fst) W.weight W.label (W.H z.snd z.snd)) := by
  let C := A.product B
  let U : Variation C.M (r+r) := V.productSum W hw.symm
  let P := fun (z : C.X) (e : RationalChange r) =>
    e.TorusMatch V.weight V.label (V.H z.fst z.fst) W.weight W.label (W.H z.snd z.snd)
  let F := {Y ∈ U.data.special | ∃ b : ℕ, 0 < b ∧ ∀ z ∈ (Y : Set C.X), ∃ e : RationalChange r, e.Cleared b ∧ P z e}
  have hc : F.Countable := (U.countable_special_smooth C.smooth (U.closedTransported C.smooth)).mono fun _ hy => hy.1
  let f : C.X → A.X := ProjectiveModel.Product.fst
  have h : (whole A.X : Set A.X) ⊆ f '' locus F := by
    intro x _
    obtain ⟨y, e, he⟩ := hm x
    obtain ⟨b, hb, hd⟩ := e.exists_cleared
    obtain ⟨Y, hY, hz, ht⟩ := special_of_match V W hw (z := ⟨x, y⟩) he hd
    exact ⟨⟨x, y⟩, mem_iUnion₂.mpr ⟨Y, ⟨hY, b, hb, ht⟩, hz⟩, rfl⟩
  obtain ⟨T, ht, hT, hh⟩ := finite_image_cover (A := A) (B := C) (A.M.regular_fst B.M) hc (whole A.X) h
  obtain ⟨ha, b, hb, hp⟩ := bounded_union (A := C) (P := P) hT (fun Y hy => ⟨hs Y (ht hy).1, (ht hy).2⟩)
  refine ⟨b, locus T, hb, hT.isClosed_biUnion (fun Y _ => Y.isClosed), ha, ?_, hp⟩
  intro x
  obtain ⟨⟨t, y⟩, hy, rfl⟩ := hh (mem_univ x)
  exact ⟨y, hy⟩

end
end ZilberPink.Coordinates.TernaryHeight
