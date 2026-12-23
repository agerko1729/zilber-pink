import ZilberPink.Isolation.Slices
import ZilberPink.OrbitLoss.Fibers

/-!
# Rank thresholds and isolated points
-/

/-!
## Closed Hodge loci and isolated points on subvarieties

Fix a variation and an orbit rank threshold. If the locus below
the threshold is not closed, there is an irreducible input on
which the isolated points below the threshold are dense. This
input has period dimension equal to its source dimension.
Isolation is with respect to inclusion of algebraic subvarieties.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Set TopologicalSpace
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
local notation "S" => whole B.X

/-- The orbit dimension of the point Mumford–Tate group is less than `q`. -/
def rankBelow (q : ℤ) : Set B.X := {x | V.pointOrbitRank x < q}

/-- The singleton is maximal among subvarieties of `Y` of rank less than `q`. -/
def isolatedBelow (q : ℤ) (Y : Subvariety B.X) : Set B.X :=
  {x | x ∈ (Y : Set B.X) ∧ V.pointOrbitRank x < q ∧
    ∀ W ≤ Y, x ∈ (W : Set B.X) → V.data.a W < q → W = point x}

def isolatedDrops (Y : Subvariety B.X) : Set B.X := isolatedBelow V (V.data.a Y) Y

variable {q : ℤ} {Y : Subvariety B.X}

theorem isolatedBelow_full_period (h : (isolatedBelow V q Y).Nonempty) :
    V.data.p Y = sdim Y := by
  obtain ⟨x, hx, hl, hm⟩ := h
  have hg : CodimensionTest.OrbitGrowth V (point x) Y := by
    intro W hw he
    rw [Variation.domain_point]
    exact hl.trans_le (le_of_not_gt fun h => he.ne' (hm W hw (he.le rfl) h))
  have hb := CodimensionTest.relative_fiber V (singleton_subset_iff.mpr hx) hg
  rw [B.point_dim, V.period_point, sub_self] at hb
  exact le_antisymm (V.period_le_sdim Y) (sub_nonpos.mp hb)

theorem isolated_whole_iff (x : B.X) :
    x ∈ isolatedDrops V S ↔ point x ∈ maximalMembers (properSpecial (B := B) V) := by
  constructor
  · rintro ⟨_, hx, hm⟩
    have he : x ∈ strictDrops (B := B) V := hx
    rw [strictDrops_eq_locus] at he
    obtain ⟨Z, hZ, hz⟩ := mem_iUnion₂.mp he
    refine ⟨?_, fun W hw hlt => hlt.ne' (hm W (le_whole W) (hlt.le rfl)
      (V.domain_lt_of_special_smooth B.smooth hw.1 hw.2))⟩
    rwa [hm Z (le_whole Z) hz (V.domain_lt_of_special_smooth B.smooth hZ.1 hZ.2)] at hZ
  rintro ⟨hs, hm⟩
  refine ⟨mem_univ x, ?_, fun W _ hx hw => ?_⟩
  · simpa only [Variation.domain_point] using V.domain_lt_of_special_smooth B.smooth hs.1 hs.2
  obtain ⟨Z, hZ, hle, he⟩ := V.exists_special_above B.smooth.1 W
  have hl := (V.domain_eq_smooth B.smooth hle he.symm).symm.trans_lt hw
  have hp : Z < S := lt_of_le_of_ne (le_whole Z) (ne_of_apply_ne _ hl.ne)
  have hi : point x ≤ W := singleton_subset_iff.mpr hx
  exact (hi.eq_or_lt.resolve_right (fun hh => hm Z ⟨hZ, hp⟩ (hh.trans_le hle))).symm

theorem finite_isolatedBelow (h : IsClosed (rankBelow (B := B) V q)) (Y : Subvariety B.X) :
    (isolatedBelow V q Y).Finite := by
  letI := B.M.noetherian
  have hc := Y.isClosed.inter h
  let T := maximalMembers (inside ((Y : Set B.X) ∩ rankBelow V q))
  have hf : T.Finite := finite_maximalMembers_inside hc
  have hi : Function.Injective (point : B.X → Subvariety B.X) := by
    intro x y he
    exact he.le rfl
  refine (hf.preimage hi.injOn).subset ?_
  rintro x ⟨hx, hl, hm⟩
  refine ⟨singleton_subset_iff.mpr ⟨hx, hl⟩, fun Z hZ hlt => ?_⟩
  obtain ⟨y, hy, he⟩ := (V.domain_isGreatest Z).1
  exact hlt.ne' (hm Z (hZ.trans inter_subset_left) (hlt.le rfl) (he ▸ (hZ hy).2))

private theorem nondense_of_finite (hq : q ≤ V.data.a Y) (h : (isolatedBelow V q Y).Finite) :
    ¬ (Y : Set B.X) ⊆ closure (isolatedBelow V q Y) := by
  rw [h.isClosed.closure_eq]
  obtain ⟨x, hx, he⟩ := (V.domain_isGreatest Y).1
  exact fun hs => (hs hx).2.1.not_ge (he.symm ▸ hq)

variable (P : SmoothPiece B Y)

theorem preimage_isolatedBelow :
    P.val ⁻¹' isolatedBelow V q Y = isolatedBelow (V.pullback P.regular) q (whole P.B.X) := by
  ext x
  constructor
  · rintro ⟨_, hx, hm⟩
    refine ⟨mem_univ x, hx, fun W _ hw ha => ?_⟩
    let Z := P.regular.imageClosure W
    have hle : Z ≤ Y := closure_minimal (fun _ hy => (P.range_val.subset (image_subset_range _ _ hy)).2) Y.isClosed
    rw [(V.pullback_ranks P.regular B.smooth W).2] at ha
    have he := hm Z hle (subset_closure (mem_image_of_mem _ hw)) ha
    refine le_antisymm (fun y hy => P.embedding.injective ?_) (singleton_subset_iff.mpr hw)
    exact he.le (subset_closure (mem_image_of_mem _ hy))
  rintro ⟨_, hx, hm⟩
  refine ⟨(P.range_val.subset (mem_range_self x)).2, hx, fun Z hz hy ha => ?_⟩
  obtain ⟨W, he, hW⟩ := lift_on_piece P hz hy
  have h₀ := hm W (le_whole W) hW (by rwa [(V.pullback_ranks P.regular B.smooth W).2, he])
  rw [← he, h₀]
  apply SetLike.coe_injective
  change closure (P.val '' {x}) = {P.val x}
  rw [image_singleton, isClosed_singleton.closure_eq]

theorem isolated_dense_piece (hd : (Y : Set B.X) ⊆ closure (isolatedDrops V Y)) :
    Dense (isolatedDrops (V.pullback P.regular) (whole P.B.X)) := by
  rw [isolatedDrops, (V.pullback_ranks P.regular B.smooth _).2, P.image_of_whole, ← preimage_isolatedBelow]
  exact dense_preimage_piece P (fun _ h => h.1) hd

/-- Dense low-rank points yield dense isolated low-rank points
on some input of unchanged generic orbit rank. -/
theorem exists_dense_isolatedBelow
    (hd : (Y : Set B.X) ⊆ closure (rankBelow V q ∩ (Y : Set B.X))) :
    ∃ Z ≤ Y, V.data.a Z = V.data.a Y ∧ V.data.p Z = sdim Z ∧
      (Z : Set B.X) ⊆ closure (isolatedBelow V q Z) := by
  letI := B.M.noetherian
  letI : WellFoundedLT (Subvariety B.X) :=
    StrictMono.wellFoundedLT (f := fun Z : Subvariety B.X => (⟨Z, Z.isClosed⟩ : Closeds B.X))
      (fun _ _ h => h)
  let F := {Z : Subvariety B.X | Z ≤ Y ∧ V.data.a Z = V.data.a Y ∧
    (Z : Set B.X) ⊆ closure (rankBelow V q ∩ (Z : Set B.X))}
  obtain ⟨Z, ⟨hle, ha, hZ⟩, hm⟩ := wellFounded_lt.has_min F ⟨Y, le_rfl, rfl, hd⟩
  have hz : (Z : Set B.X) ⊆ closure (isolatedBelow V q Z) := by
    by_contra hn
    let A := {W : Subvariety B.X | W ≤ Z ∧ 0 < sdim W ∧ V.data.a W < q}
    have hsub : rankBelow V q ∩ (Z : Set B.X) ⊆ isolatedBelow V q Z ∪ locus A := by
      rintro x ⟨hx, hxZ⟩
      by_cases hi : x ∈ isolatedBelow V q Z
      · exact Or.inl hi
      right
      have h : ¬ ∀ W ≤ Z, x ∈ (W : Set B.X) → V.data.a W < q → W = point x :=
        fun ht => hi ⟨hxZ, hx, ht⟩
      push Not at h
      obtain ⟨W, hw, hxW, hwq, he⟩ := h
      have hlt : point x < W := lt_of_le_of_ne (singleton_subset_iff.mpr hxW) he.symm
      have hp := sdim_strictMono B.smooth.1 hlt
      rw [B.point_dim] at hp
      exact mem_iUnion₂.mpr ⟨W, ⟨hw, hp, hwq⟩, hxW⟩
    have hd' : (Z : Set B.X) ⊆ closure (locus A) := by
      by_contra hh
      obtain ⟨x, hx, hx₁, hx₂⟩ := Z.isIrreducible.2 _ _ isClosed_closure.isOpen_compl
        isClosed_closure.isOpen_compl (not_subset.mp hn) (not_subset.mp hh)
      have he := closure_mono hsub (hZ hx)
      rw [closure_union] at he
      exact he.elim hx₁ hx₂
    obtain ⟨C, hc, he, hC⟩ := exists_dense_slice V (fun W (h : W ∈ A) => ⟨h.1, h.2.1⟩) hd'
    refine hm C ⟨hc.le.trans hle, he.trans ha, hC.trans (closure_mono ?_)⟩ hc
    rintro x ⟨hx, W, hw, T, _, ht, hxT, _⟩
    exact ⟨((V.domain_isGreatest W).2 ⟨x, ht hxT, rfl⟩).trans_lt hw.2.2, hx⟩
  obtain ⟨z, hz'⟩ := Z.isIrreducible.1
  obtain ⟨x, _, hx⟩ := mem_closure_iff.mp (hz hz') univ isOpen_univ (mem_univ z)
  exact ⟨Z, hle, ha, isolatedBelow_full_period V ⟨x, hx⟩, hz⟩

theorem closed_below_iff_nondense (q : ℤ) :
    IsClosed (rankBelow (B := B) V q) ↔ ∀ Y, q ≤ V.data.a Y → V.data.p Y = sdim Y →
      ¬ (Y : Set B.X) ⊆ closure (isolatedBelow V q Y) := by
  refine ⟨fun h Y hy _ => nondense_of_finite V hy (finite_isolatedBelow V h Y), fun h => ?_⟩
  letI := B.M.noetherian
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨Y, hy, hxy⟩ := exists_maximal_inside isClosed_closure
    (show point x ∈ inside (closure (rankBelow V q)) from singleton_subset_iff.mpr hx)
  have hl : V.data.a Y < q := by
    by_contra! he
    obtain ⟨Z, _, ha, hp, hd⟩ := exists_dense_isolatedBelow V (GenericSlice.dense_in_component hy)
    exact h Z (he.trans_eq ha.symm) hp hd
  exact ((V.domain_isGreatest Y).2 ⟨x, hxy rfl, rfl⟩).trans_lt hl

theorem closed_below_iff_finite (q : ℤ) :
    IsClosed (rankBelow (B := B) V q) ↔ ∀ Y, q ≤ V.data.a Y → V.data.p Y = sdim Y →
      (isolatedBelow V q Y).Finite := by
  refine ⟨fun h Y _ _ => finite_isolatedBelow V h Y, fun h => (closed_below_iff_nondense V q).mpr ?_⟩
  exact fun Y hy hp => nondense_of_finite V hy (h Y hy hp)

/-- A test for one fixed variation on full-rank inputs of full
period dimension. There is no condition on its monodromy or level. -/
theorem closed_iff_isolated_nondense :
    IsClosed (strictDrops (B := B) V) ↔ ∀ Y, V.data.a Y = V.data.a S → V.data.p Y = sdim Y →
      ¬ (Y : Set B.X) ⊆ closure (isolatedDrops V Y) := by
  change IsClosed (rankBelow V (V.data.a S)) ↔ _
  rw [closed_below_iff_nondense]
  constructor
  · intro h Y ha hp
    rw [isolatedDrops, ha]
    exact h Y ha.ge hp
  intro h Y ha hp
  have he := le_antisymm (V.domain_mono (le_whole Y)) ha
  rw [← he]
  exact h Y he hp

theorem closed_iff_isolated_finite :
    IsClosed (strictDrops (B := B) V) ↔ ∀ Y, V.data.a Y = V.data.a S → V.data.p Y = sdim Y →
      (isolatedDrops V Y).Finite := by
  constructor
  · intro h Y ha _
    rw [isolatedDrops, ha]
    exact finite_isolatedBelow V h Y
  intro h
  exact (closed_iff_isolated_nondense V).mpr fun Y ha hp => nondense_of_finite V le_rfl (h Y ha hp)

end
end ZilberPink.Coordinates.OrbitLoss

/-!
## Isolated points and maximal low-rank subvarieties of bounded codimension

An isolated point test in dimensions at most `d` controls the
maximal low-rank subvarieties of source codimension at most `d`
inside any input. For such maximal subvarieties, source
codimension is at most period codimension. Testing either
codimension on all inputs gives the same point test.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Set TopologicalSpace
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
local notation "S" => whole B.X

def IsolatedTest (q d : ℤ) : Prop :=
  ∀ Y, q ≤ V.data.a Y → V.data.p Y = sdim Y → sdim Y ≤ d →
    ¬ (Y : Set B.X) ⊆ closure (isolatedBelow V q Y)

def belowIn (q : ℤ) (Y : Subvariety B.X) : Set (Subvariety B.X) :=
  {Z | Z ≤ Y ∧ V.data.a Z < q}

def sourceBelow (q d : ℤ) (Y : Subvariety B.X) : Set (Subvariety B.X) :=
  {Z ∈ maximalMembers (belowIn V q Y) | sdim Y ≤ sdim Z + d}

def periodBelow (q d : ℤ) (Y : Subvariety B.X) : Set (Subvariety B.X) :=
  {Z ∈ maximalMembers (belowIn V q Y) | V.data.p Y ≤ V.data.p Z + d}

variable {q d : ℤ} {Y : Subvariety B.X}

theorem periodBelow_subset : periodBelow V q d Y ⊆ sourceBelow V q d Y := by
  rintro Z ⟨hz, hp⟩
  have hg : CodimensionTest.OrbitGrowth V Z Y := fun W hw hl =>
    hz.1.2.trans_le (le_of_not_gt fun h => hz.2 W ⟨hw, h⟩ hl)
  have hb := CodimensionTest.relative_fiber V hz.1.1 hg
  exact ⟨hz, by omega⟩

theorem maximal_below_whole :
    maximalMembers (belowIn V (V.data.a S) S) = maximalMembers (properSpecial (B := B) V) := by
  have hsub : properSpecial (B := B) V ⊆ belowIn V (V.data.a S) S :=
    fun _ h => ⟨h.2.le, V.domain_lt_of_special_smooth B.smooth h.1 h.2⟩
  have habove (Z) (hZ : Z ∈ belowIn V (V.data.a S) S) :
      ∃ W ∈ properSpecial (B := B) V, Z ≤ W := by
    obtain ⟨W, hw, hz, he⟩ := V.exists_special_above B.smooth.1 Z
    have hl := (V.domain_eq_smooth B.smooth hz he.symm).symm.trans_lt hZ.2
    exact ⟨W, ⟨hw, lt_of_le_of_ne (le_whole W) (ne_of_apply_ne _ hl.ne)⟩, hz⟩
  ext Z
  constructor
  · rintro ⟨hz, hm⟩
    obtain ⟨W, hw, hzw⟩ := habove Z hz
    have he := hzw.eq_or_lt.resolve_right (hm W (hsub hw))
    exact ⟨he.symm ▸ hw, fun W hw => hm W (hsub hw)⟩
  rintro ⟨hz, hm⟩
  refine ⟨hsub hz, fun W hw hlt => ?_⟩
  obtain ⟨T, ht, hwt⟩ := habove W hw
  exact hm T ht (hlt.trans_le hwt)

private theorem wf (B : ModelObj) : WellFounded ((· < ·) : Subvariety B.X → Subvariety B.X → Prop) := by
  letI := B.M.noetherian
  letI : WellFoundedLT (Subvariety B.X) :=
    StrictMono.wellFoundedLT (f := fun Z : Subvariety B.X => (⟨Z, Z.isClosed⟩ : Closeds B.X))
      (fun _ _ h => h)
  exact wellFounded_lt

private def smallBelow (q d : ℤ) (Y : Subvariety B.X) : Set (Subvariety B.X) :=
  {Z ∈ belowIn V q Y | sdim Y ≤ sdim Z + d}

variable {V}

private theorem IsolatedTest.nondense (h : IsolatedTest (B := B) V q d) (Y : Subvariety B.X) :
    q ≤ V.data.a Y → ¬ (Y : Set B.X) ⊆ closure (locus (smallBelow V q d Y)) := by
  induction Y using (wf B).induction with
  | h Y ih =>
    intro hq hd
    by_cases hy : sdim Y ≤ d
    · have hsub : locus (smallBelow V q d Y) ⊆ rankBelow V q ∩ (Y : Set B.X) := by
        intro x hx
        obtain ⟨W, ⟨⟨hw, hl⟩, _⟩, hxW⟩ := mem_iUnion₂.mp hx
        exact ⟨((V.domain_isGreatest W).2 ⟨x, hxW, rfl⟩).trans_lt hl, hw hxW⟩
      obtain ⟨Z, hz, ha, hp, he⟩ := exists_dense_isolatedBelow V (hd.trans (closure_mono hsub))
      exact h Z (hq.trans_eq ha.symm) hp (((sdim_strictMono B.smooth.1).monotone hz).trans hy) he
    have hh : ∀ W ∈ smallBelow V q d Y, W ≤ Y ∧ 0 < sdim W := by
      rintro W ⟨⟨hw, _⟩, he⟩
      exact ⟨hw, by omega⟩
    obtain ⟨C, hc, ha, hC⟩ := exists_dense_slice V hh hd
    refine ih C hc (hq.trans_eq ha.symm) (hC.trans (closure_mono ?_))
    rintro x ⟨_, W, ⟨⟨_, hw⟩, hl⟩, T, ht, htw, hx, he⟩
    have hs := sdim_strictMono B.smooth.1 hc
    exact mem_iUnion₂.mpr ⟨T, ⟨⟨ht, (V.domain_mono htw).trans_lt hw⟩, by omega⟩, hx⟩

theorem IsolatedTest.finite_source (h : IsolatedTest (B := B) V q d) (Y : Subvariety B.X) :
    (sourceBelow V q d Y).Finite := by
  letI := B.M.noetherian
  induction Y using (wf B).induction with
  | h Y ih =>
    by_cases hy : V.data.a Y < q
    · refine (finite_singleton Y).subset ?_
      rintro Z ⟨⟨⟨hz, _⟩, hm⟩, _⟩
      exact hz.eq_or_lt.resolve_right (hm Y ⟨le_rfl, hy⟩)
    let D := (Y : Set B.X) ∩ closure (locus (smallBelow V q d Y))
    have hn := h.nondense Y (le_of_not_gt hy)
    have hD : IsClosed D := Y.isClosed.inter isClosed_closure
    let H := maximalMembers (inside D)
    have hf : H.Finite := finite_maximalMembers_inside hD
    have hlt (W) (hw : W ∈ H) : W < Y :=
      lt_of_le_of_ne (hw.1.trans inter_subset_left) (fun e => hn (fun _ hy => (hw.1 (e.ge hy)).2))
    refine (hf.biUnion (fun W hw => ih W (hlt W hw))).subset ?_
    rintro Z ⟨⟨hz, hm⟩, hd⟩
    have hZ : Z ∈ inside D :=
      fun _ hx => ⟨hz.1 hx, subset_closure (mem_iUnion₂.mpr ⟨Z, ⟨hz, hd⟩, hx⟩)⟩
    obtain ⟨W, hw, hzw⟩ := exists_maximal_inside hD hZ
    have hwy := hlt W hw
    exact mem_iUnion₂.mpr ⟨W, hw, ⟨⟨hzw, hz.2⟩, fun T ht => hm T ⟨ht.1.trans hwy.le, ht.2⟩⟩,
      (sdim_strictMono B.smooth.1 hwy).le.trans hd⟩

theorem IsolatedTest.finite_period (h : IsolatedTest (B := B) V q d) (Y : Subvariety B.X) :
    (periodBelow V q d Y).Finite := (h.finite_source Y).subset (periodBelow_subset V)

theorem finite_isolated_of_periodBelow (h : (periodBelow V q d Y).Finite) (hp : V.data.p Y ≤ d) :
    (isolatedBelow V q Y).Finite := by
  have hi : Function.Injective (point : B.X → Subvariety B.X) := fun _ _ he => he.le rfl
  refine (h.preimage hi.injOn).subset ?_
  rintro x ⟨hx, hl, hm⟩
  refine ⟨⟨⟨singleton_subset_iff.mpr hx, ?_⟩, fun W hw hlt => hlt.ne' (hm W hw.1 (hlt.le rfl) hw.2)⟩, ?_⟩
  · rwa [Variation.domain_point]
  rwa [Variation.period_point, zero_add]

variable (V) (q d)

theorem isolatedTest_iff_period :
    IsolatedTest (B := B) V q d ↔ ∀ Y, q ≤ V.data.a Y → (periodBelow V q d Y).Finite := by
  refine ⟨fun h Y _ => h.finite_period Y, fun h Y hy hp hd => ?_⟩
  have hf := finite_isolated_of_periodBelow (h Y hy) (hp.le.trans hd)
  rw [hf.isClosed.closure_eq]
  obtain ⟨x, hx, he⟩ := (V.domain_isGreatest Y).1
  exact fun hs => (hs hx).2.1.not_ge (he.symm ▸ hy)

theorem isolatedTest_iff_source :
    IsolatedTest (B := B) V q d ↔ ∀ Y, q ≤ V.data.a Y → (sourceBelow V q d Y).Finite :=
  ⟨fun h Y _ => h.finite_source Y, fun h => (isolatedTest_iff_period V q d).mpr
    (fun Y hy => (h Y hy).subset (periodBelow_subset V))⟩

theorem isolatedTest_whole :
    IsolatedTest (B := B) V (V.data.a S) d ↔
      ∀ Y, V.data.a Y = V.data.a S → V.data.p Y = sdim Y → sdim Y ≤ d →
        ¬ (Y : Set B.X) ⊆ closure (isolatedDrops V Y) := by
  constructor
  · intro h Y ha
    rw [isolatedDrops, ha]
    exact h Y ha.ge
  intro h Y ha
  have he := le_antisymm (V.domain_mono (le_whole Y)) ha
  rw [← he]
  exact h Y he

/-- Only lower-dimensional point tests enter the finiteness
criterion for positive-period maximal proper specials. -/
theorem finite_positive_maximal
    (h : ∀ Y, V.data.a Y = V.data.a S → V.data.p Y = sdim Y → sdim Y < V.data.p S →
      ¬ (Y : Set B.X) ⊆ closure (isolatedDrops V Y)) :
    {Z ∈ maximalMembers (properSpecial (B := B) V) | 0 < V.data.p Z}.Finite := by
  have ht := (isolatedTest_whole V (V.data.p S - 1)).mpr (fun Y ha hp hd => h Y ha hp (by omega))
  refine (ht.finite_period S).subset ?_
  rintro Z ⟨hz, hp⟩
  exact ⟨(maximal_below_whole V).symm ▸ hz, by omega⟩

end
end ZilberPink.Coordinates.OrbitLoss
