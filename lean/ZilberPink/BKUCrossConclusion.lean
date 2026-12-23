import ZilberPink.BKUCrossProducts
import ZilberPink.BKUCrossDivisor
import ZilberPink.AffinePowerJoint
import ZilberPink.BKUCrossMixed
import ZilberPink.BKUCrossSingle
import ZilberPink.BKUCoupledFinite

/-!
# Unconditional finiteness in products of punctured lines

The loss of at least two on a dominant pair requires
no simplicity or arithmetic hypothesis. This controls
retaining divisors on products, and all retained relative
optima if at most two coordinate functions vary.
-/

/-!
## Ordered powers of a punctured line with a free parameter
-/

namespace ZilberPink.Coordinates.LineProduct

open Set WeightedVariation AffineLine ModelObj ProjectiveModel
noncomputable section
open Classical

variable (D : ModelObj) {P : Finset ℂ} {w : ℤ} (W : WeightedVariation (model P) w) (n : ℕ)

def slot (j : Fin n) : Axis (D.power (base P) n) w :=
  ⟨P, W, D.slot (base P) n j, D.slot_regular (base P) n j⟩

def slots := (List.finRange n).map (slot D W n)

theorem systems_slots : systems (slots D W n) = D.slotList (base P) W n := by
  unfold systems slots ModelObj.slotList
  rw [List.map_map]
  rfl

theorem slots_finitePairs (h : LargeMoving W.V) (Y : Subvariety (D.power (base P) n).X) :
    FinitePairs (slots D W n) Y := by
  apply finitePairs_of_large _ Y
  intro a ha
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
  exact h

theorem retained_power_optima (h : LargeMoving W.V) (Y : Subvariety (D.power (base P) n).X) :
    {Z ∈ optima (D.joint (base P) W n).V.data.e (inside (Y : Set (D.power (base P) n).X)) |
      Retains (slots D W n) Z Y}.Finite := by
  have hh := (slots_finitePairs D W n h Y).optima_finite
  rw [systems_slots] at hh
  exact hh

theorem slots_fiberBound :
    FiberBound (slots D W n).toFinset (whole (D.power (base P) n).X) (sdim (whole D.X)) := by
  intro Z _ hv
  obtain ⟨x, hx⟩ := Z.isIrreducible.1
  apply (D.power (base P) n).dim_le_of_finite_fiber D (D.param_regular (base P) n) hx
  refine (finite_singleton x).subset fun y hy => mem_singleton_iff.mpr ?_
  apply D.power_ext (base P) hy.2
  intro j
  have hj : slot D W n j ∈ (slots D W n).toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  exact not_ne_iff.mp fun hn => hv _ hj ⟨y, hy.1, x, hx, hn⟩

theorem slots_dimension :
    sdim (whole D.X) + (slots D W n).toFinset.card ≤ sdim (whole (D.power (base P) n).X) := by
  have hh := List.toFinset_card_le (slots D W n)
  have hl : (slots D W n).length = n := by simp [slots]
  rw [D.dim_power, show sdim (whole (base P).X) = 1 from sdim_whole P, mul_one]
  omega

end
end ZilberPink.Coordinates.LineProduct

/-!
## Relative optima with one exceptional pair of projections
-/

namespace ZilberPink.Coordinates.LineProduct

open Set WeightedVariation PairLoss
noncomputable section
variable {B : ModelObj} {w : ℤ} {L : List (Axis B w)} {Y : Subvariety B.X}
    {a b : Axis B w} {r : ℕ} {V : Variation B.M r}

theorem ExceptPair.represented_optima (hf : ExceptPair L Y a b) (hh : (a.curvesTwo b).Finite)
    (hv : (sum (systems L)).V.LocalHodgeRepresentation V) :
    {Z ∈ optima V.data.e (inside (Y : Set B.X)) | Retains L Z Y}.Finite := by
  letI := B.M.noetherian
  let F := cuts L ∪ a.doubleCuts b
  have he : F.Finite := (cuts_finite L).union (hh.image _)
  have hd (D : Set B.X) (h : D ∈ F) : IsClosed D :=
    h.elim (cuts_closed L) (a.doubleCuts_closed b)
  have hc (S : Set (Set B.X)) (hs : S ⊆ F) :
      (maximalMembers (inside ((Y : Set B.X) ∩ ⋂₀ S))).Finite :=
    finite_maximalMembers_inside (Y.isClosed.inter (isClosed_sInter (fun D h => hd D (hs h))))
  apply (he.powerset.biUnion hc).subset
  rintro Z ⟨⟨hle, ho⟩, hr⟩
  let S := {D ∈ F | (Z : Set B.X) ⊆ D}
  refine mem_iUnion₂.mpr ⟨S, fun _ h => h.1, subset_inter hle (subset_sInter (fun _ h => h.2)), ?_⟩
  intro T ht hlt
  have hy : T ≤ Y := ht.trans inter_subset_left
  have h₁ := ho T hy hlt
  have h₂ := sdim_strictMono B.smooth.1 hlt
  have h₃ := hv.increment B.smooth hlt.le
  simp only [Variation.source_defect_sdim] at h₁
  have h₄ : 2 ≤ loss (B := B) (sum (systems L)) Z T := by unfold loss; omega
  obtain ⟨D, h, hzD, htD⟩ := hf.separate hlt.le hy hr h₄
  exact htD ((ht.trans inter_subset_right).trans (sInter_subset_of_mem (show D ∈ S from ⟨h, hzD⟩)))

theorem ExceptPair.optima_finite (hf : ExceptPair L Y a b) (hh : (a.curvesTwo b).Finite) :
    {Z ∈ optima (sum (systems L)).V.data.e (inside (Y : Set B.X)) | Retains L Z Y}.Finite :=
  hf.represented_optima hh (.refl _)

/-- Only one potentially exceptional pair is possible if
no more than two of the projected inputs vary. -/
theorem exceptPair_of_varies (h : ∀ c ∈ L, c.varies Y → c = a ∨ c = b) : ExceptPair L Y a b := by
  intro c hc d hd hne he
  have h₁ : c.varies Y := by
    apply (c.varies_iff Y).mpr
    rw [← c.fst_image d Y, he]
    refine le_antisymm (le_whole _) fun x _ => ?_
    obtain ⟨y, _⟩ := (whole (AffineLine.Space d.P)).isIrreducible.1
    exact subset_closure ⟨⟨x, y⟩, mem_univ _, rfl⟩
  have h₂ : d.varies Y := by
    apply (d.varies_iff Y).mpr
    rw [← c.snd_image d Y, he]
    refine le_antisymm (le_whole _) fun x _ => ?_
    obtain ⟨y, _⟩ := (whole (AffineLine.Space c.P)).isIrreducible.1
    exact subset_closure ⟨⟨y, x⟩, mem_univ _, rfl⟩
  right
  right
  rcases h c hc h₁ with hu | hu <;> rcases h d hd h₂ with hv | hv
  · exact (hne (hu.trans hv.symm)).elim
  · exact .inl ⟨hu, hv⟩
  · exact .inr ⟨hu, hv⟩
  exact (hne (hu.trans hv.symm)).elim

end
end ZilberPink.Coordinates.LineProduct

/-! ## Divisors and relative optima -/

namespace ZilberPink.Coordinates.LineProduct

open Set AffineLine WeightedVariation CodimensionTest
noncomputable section
open Classical

variable {B : ModelObj} {w : ℤ} (L : List (Axis B w)) (Y : Subvariety B.X)

theorem Axis.curvesTwo_finite (a b : Axis B w) : (a.curvesTwo b).Finite :=
  a.system.V.coupled_finite b.system.V (b.system.weight.trans a.system.weight.symm)

theorem finiteDoublePairs : FiniteDoublePairs L := fun a _ b _ => a.curvesTwo_finite b

theorem doubleDrops_finite :
    FiniteLocus (doubleDrops L Y) ∧ PairProjector.Bound (B := B) (systems L) Y (locus (doubleDrops L Y)) :=
  ⟨(finiteDoublePairs L).finiteLocus Y, (finiteDoublePairs L).projector_bound Y⟩

theorem divisors_finite {k : ℤ} (hf : FiberBound L.toFinset Y k) (hk : k + L.toFinset.card ≤ sdim Y) :
    (divisors L Y).Finite :=
  (finiteDoublePairs L).divisors_finite hf hk

theorem mixed_divisors_finite (T : List (LineSystem w)) :
    (divisors (axes T) (whole (ambient T).X)).Finite :=
  (finiteDoublePairs (axes T)).divisors_of_separates
    (fun x _ y _ h => axes_separate T x y h) (ambient_dimension T).ge

theorem power_divisors_finite (D : ModelObj) {P : Finset ℂ} (W : WeightedVariation (model P) w) (n : ℕ) :
    (divisors (slots D W n) (whole (D.power (base P) n).X)).Finite :=
  divisors_finite _ _ (slots_fiberBound D W n) (slots_dimension D W n)

/-- A strict drop for the period defect in codimension one
also gives a strict drop for the source defect. This holds
for any variation locally represented by the joint system. -/
theorem represented_period_divisors {r : ℕ} {V : Variation B.M r}
    (hv : (sum (systems L)).V.LocalHodgeRepresentation V) :
    {Z | Z ≤ Y ∧ Retains L Z Y ∧ sdim Y ≤ sdim Z + 1 ∧ V.data.δ Z < V.data.δ Y} ⊆ divisors L Y := by
  rintro Z ⟨hz, hr, hd, he⟩
  have hl : Z < Y := lt_of_le_of_ne hz fun h => he.ne (congrArg _ h)
  have hm := sdim_strictMono B.smooth.1
  have ho : Z ∈ optima V.data.δ (inside (Y : Set B.X)) := by
    refine ⟨hz, fun T ht hlt => ?_⟩
    have h₁ := hm hlt
    rcases (show T ≤ Y from ht).eq_or_lt with rfl | hh
    · exact he
    have h₂ := hm hh
    omega
  have hi := (period_optima_subset (A := B) V _ ho).2 Y Subset.rfl hl
  have hj := hv.increment B.smooth hz
  refine ⟨hz, hr, hd, ?_⟩
  simp only [Variation.source_defect_sdim] at hi ⊢
  omega

theorem retained_optima_of_two {a b : Axis B w} (h : ∀ c ∈ L, c.varies Y → c = a ∨ c = b) :
    {Z ∈ optima (sum (systems L)).V.data.e (inside (Y : Set B.X)) | Retains L Z Y}.Finite :=
  (exceptPair_of_varies h).optima_finite (a.curvesTwo_finite b)

variable {L Y} {a b : Axis B w} {r : ℕ} {V : Variation B.M r}

theorem ExceptPair.retained_optima (hf : ExceptPair L Y a b)
    (hv : (sum (systems L)).V.LocalHodgeRepresentation V) :
    {Z ∈ optima V.data.e (inside (Y : Set B.X)) | Retains L Z Y}.Finite :=
  hf.represented_optima (a.curvesTwo_finite b) hv

theorem retained_finiteLocus {e : Subvariety B.X → ℤ}
    (h : {Z ∈ optima e (inside (Y : Set B.X)) | Retains L Z Y}.Finite) :
    FiniteLocus (retained L Y (fun Z => e Z < e Y)) := by
  apply finiteLocus_of_finite_max B.smooth.1
  apply h.subset
  rintro Z ⟨⟨hle, hr, he⟩, hm⟩
  refine ⟨⟨hle, fun T ht hlt => ?_⟩, hr⟩
  exact he.trans_le (le_of_not_gt fun hd => hm T ⟨ht, hr.enlarge L hlt.le ht, hd⟩ hlt)

theorem ExceptPair.retained_defects (hf : ExceptPair L Y a b)
    (hv : (sum (systems L)).V.LocalHodgeRepresentation V) :
    FiniteLocus (retained L Y (fun Z => V.data.e Z < V.data.e Y)) ∧
      FiniteLocus (retained L Y (fun Z => V.data.δ Z < V.data.δ Y)) := by
  have h := hf.retained_optima hv
  refine ⟨retained_finiteLocus h, retained_finiteLocus (h.subset ?_)⟩
  exact fun _ hz => ⟨period_optima_subset (A := B) V _ hz.1, hz.2⟩

end
end ZilberPink.Coordinates.LineProduct
