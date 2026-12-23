import ZilberPink.BKUCrossRetained
import ZilberPink.BKUFiberBranchAdditive
import ZilberPink.Elliptic.Consequences
import ZilberPink.TernaryHeight.Correspondence
import ZilberPink.TernaryHeight.ChartCost

/-!
# Height transfer through a Legendre comparison
-/

/-!
## Freezing the constant coordinates on a product of curves

An arithmetic envelope can move a constant parameter that is
transcendental. Replacing that coordinate by the constant map
preserves the Hodge data on the original locus. The replacement
map itself need not be defined over the algebraic numbers.
-/

namespace ZilberPink.Coordinates.TernaryHeight
open WeightedVariation ModelObj Set
noncomputable section
variable {A B D : ModelObj} {n : ℕ}

private theorem freeze_axis {f : B.X → D.X} (hf : B.M.RegularInCharts D.M f)
    (hd : sdim (whole D.X) ≤ 1) {Z T : Subvariety (A.product B).X} (hle : Z ≤ T) :
    ∃ (q : B.X → D.X) (hq : B.M.RegularInCharts D.M q),
      (∀ z ∈ (Z : Set (A.product B).X), q z.snd = f z.snd) ∧
      (hq.comp (A.M.regular_snd B.M)).imageClosure Z = (hq.comp (A.M.regular_snd B.M)).imageClosure T := by
  letI := D.M.t1
  let p := A.M.regular_snd B.M
  by_cases h : (hf.comp p).imageClosure Z = whole D.X
  · refine ⟨f, hf, fun _ _ => rfl, le_antisymm (closure_mono (image_mono hle)) ?_⟩
    rw [h]
    exact le_whole _
  obtain ⟨t, ht⟩ := eq_point_of_lt_curve D.smooth.1 hd h
  let q := fun _ : B.X => t
  have hq := B.M.regular_const D.M t
  refine ⟨q, hq, fun z hz => ?_, ?_⟩
  · have he : f z.snd ∈ ((hf.comp p).imageClosure Z : Set D.X) := subset_closure ⟨z, hz, rfl⟩
    rw [ht] at he
    exact (mem_singleton_iff.mp he).symm
  apply SetLike.coe_injective
  change closure ((fun _ => t) '' (Z : Set (A.product B).X)) =
    closure ((fun _ => t) '' (T : Set (A.product B).X))
  rw [Z.isIrreducible.1.image_const, T.isIrreducible.1.image_const]

variable (A D : ModelObj) (n : ℕ)

/-- If the first projection has arithmetic image closure, modifying
the constant slots keeps the joint orbit dimension unchanged upon
arithmetic enlargement. -/
theorem freeze_slots (hd : sdim (whole D.X) ≤ 1) (ha : A.M.StableOverAlgebraics)
    (hb : (origin.power D n).M.StableOverAlgebraics) {w : ℤ}
    (V : WeightedVariation A.M w) (W : WeightedVariation D.M w)
    (Z : Subvariety (A.product (origin.power D n)).X)
    (hy : Chow.DefinedOverAlgebraics A.M.chow ((A.M.regular_fst (origin.power D n).M).imageClosure Z : Set _)) :
    let B := origin.power D n
    let hc := A.M.stableOverAlgebraics_segre B.M ha hb
    ∃ (f : B.X → B.X) (hf : B.M.RegularInCharts B.M f),
      (∀ z ∈ (Z : Set (A.product B).X), f z.snd = z.snd) ∧
      let T := pullback hf (origin.joint D W n)
      let U := V.V.productSum T.V (T.weight.trans V.weight.symm)
      U.data.a (hc.envelope Z) = U.data.a Z := by
  intro B hc
  let C := A.product B
  let p := A.M.regular_fst B.M
  let q := A.M.regular_snd B.M
  have he : p.imageClosure Z = p.imageClosure (hc.envelope Z) := by
    rw [p.imageClosure_envelope hc ha (fun σ x => congrArg ProjectiveModel.Product.fst
      (A.M.act_segre B.M ha hb σ x)) Z, (ha.envelope_eq_iff _).mpr hy]
  choose g hg hi hj using fun i : Fin n => freeze_axis (B := B) (D := D) (A := A)
    (origin.slot_regular D n i) hd (hc.le_envelope Z)
  let hf := B.regular_powerMap origin D (origin.param_regular D n) hg
  refine ⟨_, hf, fun z hz => origin.power_ext D (B.param_powerMap origin D _ _ _) ?_, ?_⟩
  · intro i
    rw [B.slot_powerMap, hi i z hz]
  intro T U
  let X := pullback p V
  let L := List.ofFn fun i : Fin n => pullback ((hg i).comp q) W
  have hl : pullback q T = sum L := by
    unfold T hf
    rw [B.pullback_joint_powerMap origin D W (origin.param_regular D n) hg, pullback_sum, List.map_ofFn]
    rfl
  have hu (S : Subvariety C.X) : U.data.a S = (sum (X :: L)).V.data.a S := by
    rw [sum, ← hl]
    exact X.V.directSum_rank_comm (B := C) (pullback q T).V (T.weight.trans V.weight.symm) S
  rw [hu, hu]
  apply domain_envelope_of_images (C := C) _ hc
  intro F hF
  rcases List.mem_cons.mp hF with rfl | hF
  · exact ⟨A, V, _, p, rfl, he⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hF
  exact ⟨D, W, _, (hg i).comp q, rfl, hj i⟩

end
end ZilberPink.Coordinates.TernaryHeight

/-!
## Systems represented by elliptic sums

This class is preserved by regular pullback and direct sum. On a base
stable over the algebraic numbers it inherits the elliptic height
comparison. The map in the pullback need not be arithmetic.
-/

namespace ZilberPink.Coordinates.TernaryHeight

open Legendre.Factors WeightedVariation
noncomputable section

variable {A B : ModelObj} {w : ℤ}

/-- An elliptic sum gives a local Hodge representation of the system. -/
def FromElliptic (U : WeightedVariation B.M w) : Prop :=
  ∃ (k : ℕ) (V : Fin k → Variation B.M 2) (h : ∀ i, (V i).IsElliptic),
    (ellipticSum h).V.LocalHodgeRepresentation U.V

namespace FromElliptic

variable {U T : WeightedVariation B.M w} {k : ℕ} {V : Fin k → Variation B.M 2}

private theorem factor (h : ∀ i, (V i).IsElliptic) (i : Fin k) :
    (ellipticSum h).V.LocalHodgeRepresentation (V i) := by
  have hi : (h i).weighted ∈ List.ofFn (fun j => (h j).weighted) := List.mem_ofFn.mpr ⟨i, rfl⟩
  exact (quotient_of_mem hi).representation

private theorem represents_sum (h : ∀ i, (V i).IsElliptic) {r : ℕ} {W : Variation B.M r}
    (hq : ∀ i, W.LocalHodgeRepresentation (V i)) :
    W.LocalHodgeRepresentation (ellipticSum h).V := by
  apply representation_sum
  intro U hU
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hU
  exact hq i

theorem of_single {W : Variation B.M 2} (hw : W.IsElliptic) (hr : W.LocalHodgeRepresentation U.V) :
    FromElliptic U := by
  let V : Fin 1 → Variation B.M 2 := fun _ => W
  have h : ∀ i, (V i).IsElliptic := fun _ => hw
  exact ⟨1, V, h, (factor h 0).trans hr⟩

theorem empty (B : ModelObj) (w : ℤ) : FromElliptic (WeightedVariation.empty B.M w) := by
  let V : Fin 0 → Variation B.M 2 := Fin.elim0
  have h : ∀ i, (V i).IsElliptic := fun i => i.elim0
  exact ⟨0, V, h, representation_empty _ _⟩

theorem pullback (h : FromElliptic U) {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) :
    FromElliptic (WeightedVariation.pullback hf U) := by
  obtain ⟨k, V, hV, hq⟩ := h
  let W := fun i => (V i).pullback hf
  have hW : ∀ i, (W i).IsElliptic := hV
  have he : ellipticSum hW = WeightedVariation.pullback hf (ellipticSum hV) := by
    unfold ellipticSum joint
    rw [pullback_sum, List.map_ofFn]
    rfl
  refine ⟨k, W, hW, ?_⟩
  rw [he]
  exact hq.pullback hf

theorem plus (h : FromElliptic U) (g : FromElliptic T) : FromElliptic (U.plus T) := by
  obtain ⟨m, V, hV, hq⟩ := h
  obtain ⟨n, W, hW, hr⟩ := g
  let P := Fin.append V W
  have hP : ∀ i, (P i).IsElliptic := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [P, Fin.append_left] using hV i
    | right i => simpa only [P, Fin.append_right] using hW i
  have h₁ (i : Fin m) : (ellipticSum hP).V.LocalHodgeRepresentation (V i) := by
    simpa only [P, Fin.append_left] using factor hP (Fin.castAdd n i)
  have h₂ (i : Fin n) : (ellipticSum hP).V.LocalHodgeRepresentation (W i) := by
    simpa only [P, Fin.append_right] using factor hP (Fin.natAdd m i)
  exact ⟨m + n, P, hP, representation_pair ((represents_sum hV h₁).trans hq)
    ((represents_sum hW h₂).trans hr)⟩

theorem height (h : FromElliptic U) (hB : B.M.StableOverAlgebraics) : U.V.HasHeightComparison := by
  obtain ⟨k, V, hV, hq⟩ := h
  apply hq.heightComparison B.smooth hB
  obtain ⟨_, _, t, ht⟩ := Legendre.IsogenyHeight.ellipticSum_bases hV B.smooth hB
  exact ((ellipticSum hV).V.hasHeightComparison_iff_intrinsic B.smooth hB).mpr
    ⟨t, fun Z hZ => (ht Z hZ).1⟩

end FromElliptic
end
end ZilberPink.Coordinates.TernaryHeight

/-!
## Height comparison from fiberwise isomorphisms on a power of a curve

The original base need not admit a lift or a numbering of the
factors. On each arithmetic subvariety we use an auxiliary
correspondence and freeze its constant coordinates before taking
the arithmetic envelope.
-/

namespace ZilberPink.Coordinates.TernaryHeight
open ModelObj WeightedVariation RationalAdvance Set
noncomputable section
variable {A D : ModelObj} {w : ℤ} (W : WeightedVariation D.M w) (n : ℕ)
  (V : Variation A.M (origin.joint D W n).r) (hv : V.weight = w)

theorem FromElliptic.joint (h : FromElliptic W) : FromElliptic (B := origin.power D n) (origin.joint D W n) := by
  let B := origin.power D n
  have hs (L : List (WeightedVariation B.M w)) (hl : ∀ T ∈ L, FromElliptic T) :
      FromElliptic (sum L) := by
    induction L with
    | nil => exact FromElliptic.empty B w
    | cons U L ih => exact (hl U (.head L)).plus (ih (fun T hT => hl T (.tail U hT)))
  apply hs
  intro T hT
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hT
  exact h.pullback (origin.slot_regular D n i)

include hv in
theorem height_of_curve_matches (ha : A.M.StableOverAlgebraics)
    (hd : D.M.StableOverAlgebraics) (hc : sdim (whole D.X) ≤ 1)
    (hh : FromElliptic W)
    (hm : ∀ x : A.X, ∃ (y : (origin.power D n).X) (e : RationalChange (origin.joint D W n).r),
      e.TorusMatch V.weight V.label (V.H x x) w (origin.joint D W n).V.label ((origin.joint D W n).V.H y y)) :
    V.HasHeightComparison := by
  let B := origin.power D n
  let hb := origin.power_stable D origin_stable hd n
  let hp := A.M.stableOverAlgebraics_segre B.M ha hb
  let X : WeightedVariation A.M w := ⟨_, V, hv⟩
  let J := origin.joint D W n
  let p := A.M.regular_fst B.M
  apply (heightComparison_iff (B := A) V ha).mpr
  let F := fun (N : ℕ) (Y : Subvariety A.X) => lieDenominator V Y ≤ (2 + A.M.chartCost Y)^N
  have hF (Y : Subvariety A.X) : Monotone (fun N => F N Y) := by
    intro i j hij hi
    exact hi.trans (Nat.pow_le_pow_right (by omega) hij)
  apply uniform_of_dense_images A ha F hF
  intro Y hY
  obtain ⟨Z, he, hz⟩ := dominant_matches (A := A) (B := B) V J.V (hv.trans J.weight.symm)
    (by rwa [J.weight]) Y
  obtain ⟨f, hf, hu, hr⟩ := freeze_slots A D n hc ha hb X W Z (by rwa [he])
  let T := pullback hf J
  have hZ : ∀ z ∈ (Z : Set (A.product B).X), ∃ e : RationalChange J.r,
      e.TorusMatch V.weight V.label (V.H z.fst z.fst) T.V.weight T.V.label (T.V.H z.snd z.snd) := by
    intro z h
    change ∃ e : RationalChange J.r,
      e.TorusMatch V.weight V.label (V.H z.fst z.fst) J.V.weight J.V.label (J.V.H (f z.snd) (f z.snd))
    rw [hu z h]
    exact hz z h
  let C : Subvariety (A.product B).X := hp.envelope Z
  obtain ⟨b, hb', hm'⟩ := bounded_matches_of_orbit_eq (A := A) (B := B)
    V T.V (hv.trans T.weight.symm) (hp.le_envelope Z) hr.symm hZ
  have hf' : p.imageClosure C = Y := by
    unfold C
    rw [p.imageClosure_envelope hp ha (fun σ x => congrArg ProjectiveModel.Product.fst
      (A.M.act_segre B.M ha hb σ x)) Z, he, (ha.envelope_eq_iff Y).mpr hY]
  let R : MatchedLocus (A := A) (B := B) V T.V :=
    ⟨hv.trans T.weight.symm, b, hb', C, C.isClosed, hp.envelope_defined Z, hm'⟩
  have ht : FromElliptic (B := B) T := (FromElliptic.joint W n hh).pullback hf
  obtain ⟨N, hN⟩ := R.exponent ha hb ((ht.pullback (A := A.product B) (A.M.regular_snd B.M)).height hp)
  exact ⟨B, hb, C, hp.envelope_defined Z, hf', N, fun S _ hs h => hN S hs h⟩

end
end ZilberPink.Coordinates.TernaryHeight
