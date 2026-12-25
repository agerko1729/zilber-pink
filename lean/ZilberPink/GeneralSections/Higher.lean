import ZilberPink.ABZImage
import ZilberPink.BKUAnchorDiagonal
import ZilberPink.GeneralSections.Dimension
import ZilberPink.GeneralSections.Powers
import ZilberPink.GeneralSections.Pullback
import ZilberPink.GeneralSections.Tuples
import ZilberPink.MovingPeriods.Locus

/-!
# Very general sections of arbitrary dimension

See `high_degree_moving` for optima relative to a component and
`high_degree_of_finite_loss` for finiteness on all closed inputs.
The two results have different hypotheses. The application to
numerical atypicality is at the end of the file.
-/

namespace ZilberPink.Coordinates.FrozenOne

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)
local notation "E" => whole B.X

/-- Union of the members of codimension at most `d` losing two or
more dimensions of the moving orbit. -/
def movingLossLocus (d : ℕ) : Set B.X :=
  {x | ∃ Y : Subvariety B.X, sdim E - (d : ℤ) ≤ sdim Y ∧
    W.V.restrictedMonodromyRank Y < W.V.restrictedMonodromyRank E - 1 ∧ x ∈ (Y : Set B.X)}

variable {W} {C : Subvariety B.X} {d : ℕ}

/-- For any strict optimum the orbit loses at least two dimensions
relative even to the input, hence also to the whole base. -/
private theorem proper_drop {r : ℕ} {V : Variation B.M r} {Y Z : Subvariety B.X}
    (hZ : Z ∈ optima V.data.e (inside (Y : Set B.X))) (hl : Z < Y) :
    V.data.a Z < V.data.a E - 1 := by
  have h := hZ.2 Y Subset.rfl hl
  rw [Variation.source_defect_sdim, Variation.source_defect_sdim] at h
  have hd := sdim_strictMono B.smooth.1 hl
  have ha := V.domain_mono (le_whole Y)
  omega

/-- A single finite set contains every proper optimum of every
irreducible closed input in `C`. The finite set can depend on `T`. -/
private theorem proper_points
    (h : ∀ u ∈ (C : Set B.X), {x ∈ (C : Set B.X) |
      (W.V.frozenPair u).pointOrbitRank x < (W.V.frozenPair u).data.a E - 1}.Finite)
    (T : WeightedVariation B.M w) (ht : T.V.data.p E = 0) :
    ∃ S : Set B.X, S.Finite ∧ ∀ Y ≤ C,
      optima (W.plus T).V.data.e (inside (Y : Set B.X)) ⊆ insert Y (point '' S) := by
  letI := B.M.t1
  obtain ⟨G, hc, hg, hh⟩ := exists_finite_samples W T ht (C : Set B.X)
  let S := ⋃ u ∈ G, {x ∈ (C : Set B.X) |
    (W.V.frozenPair u).pointOrbitRank x < (W.V.frozenPair u).data.a E - 1}
  have hS : S.Finite := hg.biUnion (fun u hu => h u (hc hu))
  refine ⟨S, hS, fun Y hY Z hZ => ?_⟩
  rcases (show Z ≤ Y from hZ.1).eq_or_lt with he | hl
  · exact .inl he
  obtain ⟨z, hz⟩ := Z.isIrreducible.nonempty
  obtain ⟨u, hu, hu'⟩ := hh _ Z hZ ⟨z, hz, hY (hl.le hz)⟩
  have hd := proper_drop (B := B) hu' hl
  have hle : (Z : Set B.X) ⊆ S := fun x hx => mem_iUnion₂.mpr ⟨u, hu, hY (hl.le hx),
    (((W.V.frozenPair u).domain_isGreatest Z).2 ⟨x, hx, rfl⟩).trans_lt hd⟩
  letI := hS.to_subtype
  obtain ⟨x, hx⟩ := Cover.one_member Z.isIrreducible (fun x : S => {x.val})
    (fun _ => isClosed_singleton) (fun y hy => ⟨⟨y, hle hy⟩, rfl⟩)
  have he : z = x.val := hx hz
  exact .inr ⟨x.val, x.property, le_antisymm (singleton_subset_iff.mpr (he ▸ hz)) hx⟩

open private size_of_no_tuple from ZilberPink.GeneralSections.Tuples in
open private Variation.frozenPair_lower from ZilberPink.Geometric.Families in
/-- For each anchor at most `d` further points outside the covered
locus lose at least two dimensions relative to the ambient orbit. -/
theorem PointSection.loss_bound (hs : PointSection (B := B) W d C)
    {F : Set B.X} (hF : (C : Set B.X) ∩ movingLossLocus (B := B) W d ⊆ F)
    {u : B.X} (hu : u ∈ (C : Set B.X)) :
    let S := {x ∈ (C : Set B.X) | x ≠ u ∧ x ∉ F ∧
      (W.V.frozenPair u).pointOrbitRank x < (W.V.frozenPair u).data.a E - 1}
    S.Finite ∧ S.ncard ≤ d := by
  intro S
  suffices h : ¬∃ x : Fin (d+1) → B.X, Function.Injective x ∧ ∀ i, x i ∈ S by
    obtain ⟨hf, hd⟩ := size_of_no_tuple h
    exact ⟨hf, Nat.le_of_lt_succ hd⟩
  rintro ⟨x, hi, hx⟩
  obtain ⟨i, Z, hz, hd, he⟩ := hs.projection hu x (fun i => (hx i).1) (fun i => (hx i).2.1) hi
  refine (hx i).2.2.1 (hF ⟨(hx i).1, Z, hd, ?_, hz⟩)
  have h := he.trans_lt (hx i).2.2.2
  have hl := Variation.frozenPair_lower W.V u Z
  rw [Variation.moving_rank_whole (B := B) W.V u]
  rw [W.V.frozenPair_moving_rank (B := B) u] at h
  omega

/-- For a fixed stationary summand, all proper optima in all inputs
inside the section are singletons drawn from one finite set. -/
theorem PointSection.proper_optima (hs : PointSection (B := B) W d C)
    (hF : ((C : Set B.X) ∩ movingLossLocus (B := B) W d).Finite)
    (T : WeightedVariation B.M w) (ht : T.V.data.p E = 0) :
    ∃ S : Set B.X, S.Finite ∧ ∀ Y ≤ C,
      optima (W.plus T).V.data.e (inside (Y : Set B.X)) ⊆ insert Y (point '' S) := by
  refine proper_points ?_ T ht
  intro u hu
  obtain ⟨h, _⟩ := hs.loss_bound Subset.rfl hu
  refine ((hF.union h).insert u).subset ?_
  rintro x ⟨hx, hr⟩
  by_cases he : x = u
  · exact .inl he
  by_cases hn : x ∈ (C : Set B.X) ∩ movingLossLocus (B := B) W d
  · exact .inr (.inl hn)
  exact .inr (.inr ⟨hx, he, hn, hr⟩)

theorem PointSection.finiteOn (hs : PointSection (B := B) W d C)
    (hF : ((C : Set B.X) ∩ movingLossLocus (B := B) W d).Finite) : FiniteOn (B := B) W C := by
  intro Y hY T hT
  obtain ⟨S, hS, h⟩ := hs.proper_optima hF T hT
  exact ((hS.image _).insert Y).subset (h Y hY)

theorem ManySection.finiteOn (hs : ManySection (B := B) W d C)
    (hF : ((C : Set B.X) ∩ movingLossLocus (B := B) W d).Finite) : FiniteOn (B := B) W C :=
  hs.points.finiteOn hF

end
end ZilberPink.Coordinates.FrozenOne

namespace ZilberPink.Coordinates.LinearDegree

open Set MvPolynomial ModelObj OwnEnvelope
noncomputable section
variable (B : ModelObj) {m : ℕ}

/-- Equations given by ordered monomials of degree d+1. -/
def sectionOfDegree (d : ℕ) (v : Rows m (origin.power B (d+1)).n) : Set B.X :=
  (diagonal B (d+1)) ⁻¹' planes (origin.power B (d+1)) v

theorem pure_high_degree {d : ℕ} (hm : sdim (whole B.X) = (m : ℤ) + (d : ℤ)) :
    VeryGeneral fun v : Rows m (origin.power B (d+1)).n => PureSection B d (sectionOfDegree B d v) := by
  have ht : Function.LeftInverse (origin.slot B (d+1) 0) (diagonal B (d+1)) :=
    slot_diagonal (d+1) 0
  have h := very_general_pure_sections (B := B) (D := origin.power B (d+1)) (diagonal_regular B (d+1))
    (origin.slot_regular B (d+1) 0) ht hm isOpen_univ univ_nonempty
  exact h.mono fun _ he => he.1

private def distinct (k : ℕ) : Set (origin.power B k).X :=
  {z | Function.Injective (fun i => origin.slot B k i z)}

private theorem open_distinct (k : ℕ) : IsOpen (distinct B k) := by
  let S (i j : Fin k) := {z : (origin.power B k).X | origin.slot B k i z ≠ origin.slot B k j z}
  have he : distinct B k = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), S i j := by
    ext z
    simp only [distinct, S, mem_iInter, mem_setOf_eq, Function.Injective]
    exact ⟨fun h i j hn he => hn (h he), fun h i j he => by_contra (fun hn => h _ _ hn he)⟩
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    ((origin.slot_regular B k i).isClosed_equalizer (origin.slot_regular B k j)).isOpen_compl

variable {w : ℤ} (W : WeightedVariation B.M w) {d : ℕ}

/-- Each point in a configuration of d+2 distinct points imposes an
independent condition on forms of degree d+1. The same choice works
on all special loci in this power. -/
theorem very_general_many (hm : sdim (whole B.X) = (m : ℤ) + (d : ℤ)) :
    VeryGeneral fun v : Rows m (origin.power B (d+1)).n =>
      PureSection B d (sectionOfDegree B d v) ∧
      ∀ C ∈ inside (sectionOfDegree B d v), FrozenOne.ManySection (B := B) W d C := by
  let D := origin.power B (d+2)
  let V := (origin.joint B W (d+2)).V
  let s (v : Rows m (origin.power B (d+1)).n) : Set D.X :=
    {z | ∀ i, origin.slot B (d+2) i z ∈ sectionOfDegree B d v}
  have h : ∀ T : Subvariety D.X, sdim T < ((d+2)*m : ℕ) →
      VeryGeneral (fun v => Disjoint (s v ∩ distinct B (d+2)) (T : Set D.X)) := by
    intro T hT
    obtain ⟨p, hp, he⟩ := many_obstruction B d hT
    refine ⟨{p}, countable_singleton _, ?_, ?_⟩
    · simpa using hp
    exact fun v hv => disjoint_left.mpr fun z hz ht => hv p rfl (he v z ht hz.2 hz.1)
  have hg := expected_codimension (B := D) s (open_distinct B (d+2)) ((d+2)*m : ℕ) h
    (V.countable_special_smooth D.smooth (V.closedTransported D.smooth))
  apply ((pure_high_degree B hm).both hg).mono
  rintro v ⟨hv, he⟩
  refine ⟨hv, fun C hC T hT Z hZ heZ hn => ?_⟩
  have ht := he T hT Z hZ (fun z hz i => hC (heZ z hz i)) hn
  simpa only [hm, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right] using ht

private theorem complementary_section {Y : Subvariety B.X} (hd : sdim Y = (m : ℤ)) :
    VeryGeneral fun v : Rows m (origin.power B (d+1)).n =>
      ((Y : Set B.X) ∩ sectionOfDegree B d v).Finite := by
  let D := origin.power B (d+1)
  let f := diagonal B (d+1)
  have hi : Function.LeftInverse (origin.slot B (d+1) 0) f := slot_diagonal (d+1) 0
  let hf := diagonal_regular B (d+1)
  let T := hf.imageClosure Y
  have ht := (hf.sdim_imageClosure_eq_of_injOn Y hi.injective.injOn).trans hd
  have he : (sdim T).toNat = m := by rw [show sdim T = _ from ht, Int.toNat_natCast]
  obtain ⟨hx, _⟩ := degree_spec D T
  unfold HasDegree at hx
  rw [he] at hx
  obtain ⟨p, hp, h⟩ := hx
  refine ⟨{p}, countable_singleton _, by simpa, fun v hv => ?_⟩
  apply ((h v (hv _ rfl)).1.preimage hi.injective.injOn).subset
  exact fun x hh => ⟨subset_closure ⟨x, hh.1, rfl⟩, hh.2⟩

theorem finite_on_complementary {S : Set (Subvariety B.X)} (hS : S.Finite)
    (hd : ∀ Y ∈ S, sdim Y = (m : ℤ)) :
    VeryGeneral fun v : Rows m (origin.power B (d+1)).n =>
      (sectionOfDegree B d v ∩ ⋃ Y ∈ S, (Y : Set B.X)).Finite := by
  letI := hS.countable.to_subtype
  apply (VeryGeneral.all (fun Y : S => complementary_section B (d := d) (hd _ Y.2))).mono
  intro v hv
  rw [inter_comm, iUnion₂_inter]
  exact hS.biUnion (fun Y hY => hv ⟨Y, hY⟩)

end
end ZilberPink.Coordinates.LinearDegree

/-!
## Linear sections for a variation fixed in advance

For a fixed variation it suffices to control the intersection of
each ambient special subvariety with the section. Higher powers of
the base are unnecessary for this assertion.
-/

namespace ZilberPink.Coordinates.LinearDegree
open Set
noncomputable section

variable {B D : ModelObj} {m d : ℕ} {f : B.X → D.X} {g : D.X → B.X}

private theorem avoid_small (hf : B.M.RegularInCharts D.M f) (T : Subvariety B.X)
    (ht : sdim T < (m : ℤ)) :
    VeryGeneral (fun v : Rows m D.n => Disjoint (f ⁻¹' planes D v ∩ univ) (T : Set B.X)) := by
  let A (y : D.X) : Matrix (Fin 1) (Fin D.n) ℂ := fun _ => D.M.rep y
  have h (q : Fin 1 → Fin D.n) (y : D.X) :
      ((A y).submatrix id q).det = Pi.single (q 0) 1 ⬝ᵥ D.M.rep y := by
    rw [Matrix.det_fin_one, single_one_dotProduct]
    rfl
  obtain ⟨p, hp, he⟩ := minor_obstruction (B := D) (m := m) (Y := hf.imageClosure T) A (fun q => ⟨_, h q⟩)
    (by simpa using (hf.sdim_imageClosure_le T).trans_lt ht)
  refine ⟨{p}, countable_singleton _, by simpa, fun v hv => disjoint_left.mpr fun x hx hx' => ?_⟩
  obtain ⟨j, hj⟩ := Segre.exists_nonzero (D.M.nonzero (f x))
  refine hv p rfl (he v (f x) (subset_closure ⟨x, hx', rfl⟩)
    ⟨fun _ => j, by rw [h, single_one_dotProduct]; exact hj⟩ ?_)
  intro i
  funext l
  change D.M.rep (f x) ⬝ᵥ (fun j => v (i, j)) = 0
  rw [dotProduct_comm]
  exact hx.1 i

/-- In particular, one can take both maps to be the identity.
The exceptional hypersurfaces can depend on the entire variation. -/
theorem very_general_no_drop {w : ℤ} (W : WeightedVariation B.M w)
    (hb : FrozenOne.MovingBound (B := B) W d) (hm : sdim (whole B.X) = (m : ℤ) + (d : ℤ))
    (hf : B.M.RegularInCharts D.M f) (hg : D.M.RegularInCharts B.M g) (he : Function.LeftInverse g f) :
    VeryGeneral fun v : Rows m D.n => PureSection B d (f ⁻¹' planes D v) ∧
      ∀ C ∈ maximalMembers (inside (f ⁻¹' planes D v)),
        W.V.data.a C = W.V.data.a (whole B.X) ∧
        (∀ Y ≤ C, W.V.data.e C ≤ W.V.data.e Y) ∧
        (W.V.data.p (whole B.X) = sdim (whole B.X) → W.V.data.p C = sdim C) := by
  obtain ⟨U, ho, hn, hU⟩ := W.V.exists_open_fiber_bound B.smooth
  have h := expected_codimension (B := B) (fun v => f ⁻¹' planes D v) isOpen_univ (m : ℤ)
    (avoid_small hf) (W.V.countable_special_smooth B.smooth (W.V.closedTransported B.smooth))
  apply ((very_general_pure_sections hf hg he hm ho hn).both h).mono
  rintro v ⟨⟨hv, hv'⟩, hcut⟩
  refine ⟨hv, fun C hC => ?_⟩
  have hd := hv.2.2 C hC
  have bound (Y : Subvariety B.X) (hy : Y ≤ C) :
      W.V.data.a (whole B.X) - W.V.data.a Y ≤ sdim C - sdim Y := by
    obtain ⟨X, hX, hl, hr⟩ := W.V.exists_special_above B.smooth.1 Y
    have ha := W.V.domain_eq_smooth B.smooth hl hr.symm
    have hs := hcut X hX Y hl (Subset.trans hy hC.1) (by simpa using Y.isIrreducible.nonempty)
    have hY : 0 ≤ sdim Y := Int.natCast_nonneg _
    have ht := hb X (by omega)
    have hr := W.V.stationary_rank_antitone (le_whole X)
    dsimp only at hr
    omega
  have ha := W.V.domain_mono (le_whole C)
  refine ⟨by have := bound C le_rfl; omega, fun Y hY => ?_, fun hp => ?_⟩
  · rw [Variation.source_defect_sdim, Variation.source_defect_sdim]
    have := bound Y hY
    omega
  exact le_antisymm (W.V.period_le_sdim C) (by have := hU C (hv' C hC); omega)

end
end ZilberPink.Coordinates.LinearDegree

/-!
## Two finiteness results for sections of arbitrary dimension

The first result is relative to a component of the section. The second
also applies inside every smaller input, under a different hypothesis on
the ambient variation. In both, the stationary summand is chosen last.
-/

namespace ZilberPink.Coordinates.LinearDegree
open Set ModelObj FrozenOne
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) {d m : ℕ}
local notation "E" => whole B.X

/-- Under the bound on moving orbit losses, finiteness on each whole
component holds for every stationary summand, chosen after the section. -/
theorem high_degree_moving (hm : sdim E = (m : ℤ) + d) (h : MovingBound (B := B) W d) :
    VeryGeneral fun v : Rows m (origin.power B (d+1)).n =>
      PureSection B d (sectionOfDegree B d v) ∧
      ∀ C ∈ maximalMembers (inside (sectionOfDegree B d v)),
        ManySection (B := B) W d C ∧
        (W.V.data.p E = sdim E → W.V.data.p C = sdim C) ∧
        ∀ A : WeightedVariation B.M w, A.V.data.p E = 0 →
        (optima (W.plus A).V.data.e (inside (C : Set B.X))).Finite := by
  have hh := very_general_no_drop (B := B) (D := origin.power B (d+1)) W h hm
    (OwnEnvelope.diagonal_regular B (d+1)) (origin.slot_regular B (d+1) 0)
    (OwnEnvelope.slot_diagonal (d+1) 0)
  apply ((very_general_many B W hm).both hh).mono
  rintro v ⟨⟨hp, hs⟩, _, ht⟩
  exact ⟨hp, fun C hC => ⟨hs C hC.1, (ht C hC).2.2,
    (hs C hC.1).finite (hp.2.2 C hC) h⟩⟩

/-- If only finitely many inputs of codimension at most d lose at least
two moving dimensions, every closed input in the section is covered. -/
theorem high_degree_of_finite_loss (hm : sdim E = (m : ℤ) + d)
    (h : {Y : Subvariety B.X | (m : ℤ) ≤ sdim Y ∧
      W.V.restrictedMonodromyRank Y < W.V.restrictedMonodromyRank E - 1}.Finite) :
    VeryGeneral fun v : Rows m (origin.power B (d+1)).n =>
      PureSection B d (sectionOfDegree B d v) ∧
      ∀ C ∈ inside (sectionOfDegree B d v), FiniteOn (B := B) W C := by
  let S := {Y : Subvariety B.X | (m : ℤ) ≤ sdim Y ∧
    W.V.restrictedMonodromyRank Y < W.V.restrictedMonodromyRank E - 1}
  have hS : ∀ Y ∈ S, sdim Y = (m : ℤ) := fun Y hY =>
    W.V.dim_of_countable_rank_loss (B := B) h.countable hY.1 hY.2
  have he := finite_on_complementary B (d := d) h hS
  apply ((very_general_many B W hm).both he).mono
  rintro v ⟨⟨hp, hs⟩, hv⟩
  refine ⟨hp, fun C hC => (hs C hC).finiteOn (hv.subset ?_)⟩
  rintro x ⟨hx, Y, hY, hb, ht⟩
  exact ⟨hC hx, mem_iUnion₂.mpr ⟨Y, ⟨by omega, hb⟩, ht⟩⟩

end
end ZilberPink.Coordinates.LinearDegree

/-!
## Pullback of a section with finitely many strict drops

When the period dimension of the section equals its source dimension,
a numerical drop upstairs gives a source-defect drop on the image
closure. Maximal members occur among the components of the preimages.
-/

namespace ZilberPink.Coordinates.FrozenOne
open Set RankSections
noncomputable section
variable {A B : ModelObj} {r : ℕ} {C : Subvariety B.X} {f : A.X → B.X}
    (hf : A.M.RegularInCharts B.M f) (hr : hf.imageClosure (whole A.X) = C)

include hr in
private theorem image_excessive (V : Variation B.M r) (hp : V.data.p C = sdim C)
    {Z : Subvariety A.X} (hZ : Z ∈ (V.pullback hf).data.numerical) :
    hf.imageClosure Z ∈ excessive V C := by
  let Y := hf.imageClosure Z
  have hy : Y ≤ C := hr ▸ closure_mono (image_mono (le_whole Z))
  have h : V.data.e Y < V.data.e C := by
    have ht : (V.pullback hf).data.δ Z < (V.pullback hf).data.δ (whole A.X) := hZ.2
    unfold Data.δ at ht
    rw [(V.pullback_ranks hf B.smooth Z).2, V.pullback_period hf B.smooth Z,
      (V.pullback_ranks hf B.smooth (whole A.X)).2, V.pullback_period hf B.smooth (whole A.X), hr, hp] at ht
    rw [Variation.source_defect_sdim, Variation.source_defect_sdim]
    exact (sub_le_sub_left (V.period_le_sdim Y) _).trans_lt ht
  exact ⟨hy, h⟩

include hr in
private theorem numerical_pullback (V : Variation B.M r) (hp : V.data.p C = sdim C)
    (he : (excessive V C).Finite) : FiniteLocus (V.pullback hf).data.numerical := by
  letI := A.M.noetherian
  let F := fun Y : Subvariety B.X => maximalMembers (inside (univ ∩ f ⁻¹' (Y : Set B.X)))
  have hF : (⋃ Y ∈ excessive V C, F Y).Finite :=
    he.biUnion (fun Y _ => finite_maximalMembers_inside (isClosed_univ.inter (Y.isClosed.preimage hf.continuous)))
  apply finiteLocus_of_finite_max A.smooth.1
  refine hF.subset fun Z hZ => ?_
  have ho := Data.numerical_maximal_optimal ((V.pullback hf).data_bounds A.smooth) hZ
  exact mem_iUnion₂.mpr ⟨_, image_excessive hf hr V hp hZ.1, hf.optimal_component V B.smooth (Y := whole A.X)
    ⟨subset_univ _, fun T _ => ho.2 T (mem_univ T)⟩⟩

variable {w : ℤ} {W : WeightedVariation B.M w} {d : ℕ}
  (hs : ManySection (B := B) W d C) (hd : sdim C = (d : ℤ)) (hm : MovingBound (B := B) W d)
  (T : WeightedVariation B.M w) (hT : T.V.data.p (whole B.X) = 0)
  (hp : W.V.data.p C = sdim C)

include hr hs hd hm hT hp in
theorem ManySection.numerical : FiniteLocus ((W.plus T).V.pullback hf).data.numerical := by
  obtain ⟨F, hF, he⟩ := hs.stationary hd hm T hT
  have hc := (congrFun (ShortPower.period_plus_fixed W T hT) C).trans hp
  exact numerical_pullback hf hr _ hc ((hF.image point).subset he)

local notation "V" => Variation.pullback (WeightedVariation.V (WeightedVariation.plus W T)) hf

include hr hs hd hm hT hp in
/-- A dominant pullback needs a separate check on the singular period
values. No additional check is needed if the image is regular. -/
theorem ManySection.bku {z : A.X} {Γ : Subgroup (RationalChange (W.plus T).r)}
    (hg : (V).monodromyGroup z ≤ Γ) (hl : (V).DomainLevel A.smooth z Γ)
    (hpr : IsProperMap ((V).hodgePeriodMap hg A.smooth))
    (hsing : ∀ Y ∈ maximalMembers (inside ((V).chosenPeriodMap hg ⁻¹' (V).hodgeSingular hg)),
      (V).data.δ Y ≤ (V).data.δ (whole A.X) ∨ (V).data.p Y = 0) :
    FiniteLocus (BKU.atypical V hg) ∧ ZilberPink.locus (BKU.atypical V hg) ≠ univ := by
  apply Variation.bku_of_singular_defect hg hl hpr (ManySection.numerical hf hr hs hd hm T hT hp)
  exact fun Y hY => (hsing Y hY).imp_right Or.inl

end
end ZilberPink.Coordinates.FrozenOne

namespace ZilberPink.Coordinates.Variation
open Set

/-- A dominant pullback has no numerical atypical members. This assertion
does not concern the singularities of the period image. -/
theorem numerical_pullback_empty_of_no_drop {A B : ModelObj} {r : ℕ} (V : Variation B.M r)
    {C : Subvariety B.X} (h : ∀ Y ≤ C, V.data.e C ≤ V.data.e Y) (hp : V.data.p C = sdim C)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (hc : hf.imageClosure (whole A.X) = C) :
    (V.pullback hf).data.numerical = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro Z hz
  obtain ⟨hle, hlt⟩ := FrozenOne.image_excessive hf hc V hp hz
  exact (h _ hle).not_gt hlt

end ZilberPink.Coordinates.Variation
