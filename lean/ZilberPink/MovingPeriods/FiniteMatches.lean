import ZilberPink.MovingPeriods.Frozen
import ZilberPink.Geometric.Positive
import ZilberPink.MovingPeriods.HorizontalMatches

/-!
# Two systems with additive generic orbit dimensions

Assume the first system has full rationally simple monodromy. If
both individual ranks are maximal at a point lying on a proper
special member of the sum, its joint rank equals the generic rank
of the second system. The same holds everywhere generically on
each such member. A finite cover thus bounds the joint projector
denominator at all these points with a tested defect drop.
-/

namespace ZilberPink.Coordinates.WeightedVariation
open Set OrbitLoss RationalAdvance Dominant
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w) {z : B.X}
local notation "E" => whole B.X
local notation "J" => WeightedVariation.V (U.plus V)
local notation "α" => U.V.data.a E
local notation "β" => V.V.data.a E

/-- For generically additive systems, monodromy losses are detected
by combining the two lists of period tests. -/
theorem detects_additive {P Q : Subvariety B.X → Prop}
    (ha : (J).data.a E = α + β)
    (hu : U.V.DetectsMonodromy (B := B) z P) (hv : V.V.DetectsMonodromy (B := B) z Q) :
    (J).DetectsMonodromy (B := B) z (fun Y => P Y ∧ Q Y) := by
  obtain ⟨I, hI, r, L, hL⟩ := hu.1
  obtain ⟨K, hK, s, M, hM⟩ := hv.1
  letI := hI
  letI := hK
  let T (i : I ⊕ K) : Variation B.M (Sum.elim r s i) := match i with
    | .inl j => L j
    | .inr j => M j
  refine ⟨⟨I ⊕ K, inferInstance, Sum.elim r s, T, fun Y => ?_⟩, ?_⟩
  · change P Y ∧ Q Y ↔ _
    rw [hL, hM]
    exact ⟨fun h i => by cases i with
      | inl j => exact h.1 j
      | inr j => exact h.2 j,
      fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩⟩
  intro Y hy hp
  have hl := U.V.domain_mono (le_whole Y)
  have hr := V.V.domain_mono (le_whole Y)
  have ht : (J).data.a Y ≤ U.V.data.a Y + V.V.data.a Y :=
    U.V.directSum_domain_le V.V (U.weight.trans V.weight.symm) Y
  have hh := (Variation.plus_monodromy_bounds (B := B) U V Y).2
  rw [hu.2 Y (by omega) hp.1, hv.2 Y (by omega) hp.2] at hh
  have hm := (Variation.plus_monodromy_bounds (B := B) U V E).1
  simp only [Variation.moving_rank_whole (B := B) _ z] at hm
  exact le_antisymm ((J).restrictedMonodromyRank_le Y z) (by omega)

/-- All proper joint rank witnesses through this point have
exactly the same generic orbit dimension. -/
theorem additive_rank_loss (hf : U.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (ha : (J).data.a E = α + β)
    {x : B.X} (hu : U.V.pointOrbitRank x = α) (hv : V.V.pointOrbitRank x = β)
    {Y : Subvariety B.X} (hy : x ∈ (Y : Set B.X)) (hl : (J).data.a Y < (J).data.a E) :
    (J).data.a Y = β ∧ (J).pointOrbitRank x = β := by
  have maxRank (T : WeightedVariation B.M w) (h : T.V.pointOrbitRank x = T.V.data.a E) :
      T.V.data.a Y = T.V.data.a E := le_antisymm (T.V.domain_mono (le_whole _))
        ((T.V.domain_isGreatest _).2 ⟨x, hy, h⟩)
  obtain ⟨y, hY, he⟩ := ((J).domain_isGreatest Y).1
  have hu' := ((MovingField.left U V).max_of_max B.smooth hY he).trans (maxRank U hu)
  have hv' := ((MovingField.right U V).max_of_max B.smooth hY he).trans (maxRank V hv)
  have hm := PairLoss.simple_increment U V hf hs hu'
  have hx := ((J).domain_isGreatest Y).2 ⟨x, hy, rfl⟩
  have hk := (MovingField.right U V).orbit_le (point x)
  rw [Variation.domain_point, Variation.domain_point] at hk
  omega

/-- The same finite family and denominator bound work for all
points and witnesses. Only the first system must be simple. -/
theorem additive_cover (hf : U.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (ha : (J).data.a E = α + β) {P : Subvariety B.X → Prop}
    (hd : (J).DetectsMonodromy (B := B) z P) :
    ∃ (F : Set (Subvariety B.X)) (N : ℕ), F.Finite ∧
      (∀ T ∈ F, T ∈ properSpecial (B := B) (J) ∧ (J).data.a T = β) ∧
      ∀ (x : B.X) (Y : Subvariety B.X), U.V.pointOrbitRank x = α → V.V.pointOrbitRank x = β →
        x ∈ (Y : Set B.X) → P Y → (J).data.a Y < (J).data.a E →
        (min (pointHorizontalRank (B := B) U.V x) (pointHorizontalRank (B := B) V.V x) < α ∨
          sdim E - sdim Y < α ∨ (J).data.p E - (J).data.p Y < α) →
        (∃ T ∈ F, Y ≤ T) ∧ (J).pointOrbitRank x = β ∧ lieDenominator (B := B) (J) (point x) ≤ N := by
  obtain ⟨F, hF, hprop, hcover⟩ := hd.special_cover E
  obtain ⟨N, hN⟩ := (hF.image (lieDenominator (B := B) (J))).bddAbove
  refine ⟨{T ∈ F | (J).data.a T = β}, N, hF.subset (fun _ h => h.1),
    fun T h => ⟨(hprop h.1).1, h.2⟩, fun x Y hU hV hx hP hY hlo => ?_⟩
  obtain ⟨Z, hZ, hyz, hg⟩ := (J).exists_special_above B.smooth.1 Y
  have h₁ := (J).domain_eq_smooth B.smooth hyz hg.symm
  have hl : (J).data.a Z < (J).data.a E := by omega
  have he := (additive_rank_loss U V hf hs ha hU hV (hyz hx) hl).1
  have ht : (J).data.e Z < (J).data.e E ∨ (J).data.δ Z < (J).data.δ E := by
    rw [Variation.source_defect_sdim, Variation.source_defect_sdim]
    unfold Data.δ
    rcases hlo with hh|hh|hh
    · have h := pair_special_bound (B := B) U.V V.V (U.weight.trans V.weight.symm) x hZ (hyz hx) hU hV
      left; omega
    · have h := (sdim_strictMono B.smooth.1).monotone hyz
      left; omega
    have h := (J).period_mono hyz
    right; omega
  obtain ⟨T, hT, hzt⟩ := hcover Z (le_whole _) (hd.mono hyz hP) ht
  have hp := (hprop hT).1
  have hxy := hzt (hyz hx)
  have hr := additive_rank_loss U V hf hs ha hU hV hxy
    ((J).domain_lt_of_special_smooth B.smooth hp.1 hp.2)
  refine ⟨⟨T, ⟨hT, hr.1⟩, hyz.trans hzt⟩, hr.2, ?_⟩
  have he' := (J).group_of_max_orbit_smooth B.smooth hxy (hr.2.trans hr.1.symm)
  let Q := (J).gradingProjector x
  rw [(point_least (B := B) (J) x Q).unique (least_at_max (B := B) (J) hxy he' Q)]
  exact hN (mem_image_of_mem _ hT)

end
end ZilberPink.Coordinates.WeightedVariation

/-! ## A finite cover on the product of two different bases -/

namespace ZilberPink.Coordinates.WeightedVariation
open Set OrbitLoss RationalAdvance
noncomputable section

variable {A B : ModelObj} {w : ℤ} (U : WeightedVariation A.M w) (V : WeightedVariation B.M w)
local notation "C" => A.product B
local notation "E" => whole (ModelObj.X (A.product B))
local notation "J" => WeightedVariation.V (U.externalPair (A := A) (B := B) V)
local notation "α" => U.V.data.a (whole A.X)
local notation "β" => V.V.data.a (whole B.X)
local notation "L" => pullback (A.M.regular_fst B.M) U
local notation "R" => pullback (A.M.regular_snd B.M) V

theorem external_period : (J).data.p E = U.V.data.p (whole A.X) + V.V.data.p (whole B.X) := by
  have h := U.V.productSum_period V.V (V.weight.trans U.weight.symm)
  let T : WeightedVariation (C).M w := L
  let S : WeightedVariation (C).M w := R
  have hle (I K : WeightedVariation (C).M w) : (K.plus I).V.data.p E ≤ (I.plus K).V.data.p E :=
    (representation_pair (MovingField.right I K) (MovingField.left I K)).period_le (C).smooth _
  exact ((hle S T).antisymm (hle T S)).trans h

variable {s : A.X} {t : B.X}
    (hf : U.V.FullMonodromyLie A.smooth s)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy s)))
    (ht : NoProperRationalIdeal (lieSpace (V.V.rational_algebraicMonodromy t)))

include hf in
theorem external_additive : (J).data.a E = α + β := by
  have h := U.V.productSum_domain_right V.V (V.weight.trans U.weight.symm)
    hf.orbitFromMonodromy (whole B.X)
  rw [A.M.productVariety_whole B.M] at h
  exact (Variation.directSum_rank_comm (B := C) (V.V.pullback (A.M.regular_snd B.M))
    (U.V.pullback (A.M.regular_fst B.M)) (U.weight.trans V.weight.symm) _).trans h

include hf hs ht in
/-- Only the first variation has to be fully moving. On the second
base, the simplicity test concerns just the moving Lie algebra. -/
theorem external_cover :
    ∃ (F : Set (Subvariety (A.product B).X)) (N : ℕ), F.Finite ∧
      (∀ T ∈ F, T ∈ properSpecial (B := C) (J) ∧ (J).data.a T = β) ∧
      ∀ (x : A.X) (y : B.X) (Z : Subvariety (A.product B).X),
        U.V.pointOrbitRank x = α → V.V.pointOrbitRank y = β →
        (⟨x, y⟩ : (C).X) ∈ (Z : Set (C).X) → 0 < (L).V.data.p Z → 0 < (R).V.data.p Z →
        (J).data.a Z < α + β →
        (min (pointHorizontalRank (B := A) U.V x) (pointHorizontalRank (B := B) V.V y) < α ∨
          sdim E - sdim Z < α ∨ (J).data.p E - (J).data.p Z < α) →
        (∃ T ∈ F, Z ≤ T) ∧ (J).pointOrbitRank ⟨x, y⟩ = β ∧
          lieDenominator (B := C) (J) (point ⟨x, y⟩) ≤ N := by
  let p : (C).X := ⟨s, t⟩
  let f := A.M.regular_fst B.M
  let g := A.M.regular_snd B.M
  have hf' : Function.Surjective (fun p : (C).X => p.fst) := fun x => ⟨⟨x, t⟩, rfl⟩
  have hg' : Function.Surjective (fun p : (C).X => p.snd) := fun y => ⟨⟨s, y⟩, rfl⟩
  let T : WeightedVariation (C).M w := L
  let S : WeightedVariation (C).M w := R
  have h₁ : T.V.FullMonodromyLie (C).smooth p :=
    (U.V.pullback_fullMonodromyLie_iff_of_dense (A := C) (B := A) f hf'.denseRange p).mpr hf
  have h₂ : NoProperRationalIdeal (lieSpace (T.V.rational_algebraicMonodromy p)) := by
    exact (congrArg NoProperRationalIdeal
      (U.V.pullback_monodromy_lie_of_dense (A := C) (B := A) f hf'.denseRange p)).mpr hs
  have h₃ : NoProperRationalIdeal (lieSpace (S.V.rational_algebraicMonodromy p)) := by
    exact (congrArg NoProperRationalIdeal
      (V.V.pullback_monodromy_lie_of_dense (A := C) (B := B) g hg'.denseRange p)).mpr ht
  have hl : T.V.data.a E = α :=
    (U.V.pullback_ranks f A.smooth E).2.trans (congrArg U.V.data.a (f.imageClosure_whole hf'.denseRange))
  have hr : S.V.data.a E = β :=
    (V.V.pullback_ranks g B.smooth E).2.trans (congrArg V.V.data.a (g.imageClosure_whole hg'.denseRange))
  have ha : (T.plus S).V.data.a E = T.V.data.a E + S.V.data.a E := by
    rw [hl, hr]
    exact external_additive U V hf
  have hd := detects_additive (B := C) T S ha (T.V.simple_detects h₂) (S.V.simple_detects h₃)
  obtain ⟨F, N, hF, hM, hg⟩ := additive_cover (B := C) T S h₁ h₂ ha hd
  rw [ha, hl, hr] at hg
  rw [hr] at hM
  exact ⟨F, N, hF, hM, fun x y Z hu hv hx hy hz he hc =>
    hg ⟨x, y⟩ Z hu hv hx ⟨hy, hz⟩ he hc⟩

end
end ZilberPink.Coordinates.WeightedVariation

/-!
## Restricting the finite cover to a common base

The two variations need not be independent on the base.
Instead move the two points independently on its square and
pull the resulting finite cover back along the diagonal.
-/

namespace ZilberPink.Coordinates.WeightedVariation
open Set OrbitLoss ModelConjugation
noncomputable section

variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w) {s t : B.X}
local notation "E" => whole B.X
local notation "α" => U.V.data.a E
local notation "β" => V.V.data.a E
local notation "J" => WeightedVariation.V (U.externalPair (A := B) (B := B) V)
local notation "H" => WeightedVariation.V (U.plus V)

private theorem diagonal_cover (F : Set (Subvariety (B.product B).X)) (hF : F.Finite)
    (hM : ∀ T ∈ F, (J).data.a T = β) :
    ∃ G : Set (Subvariety B.X), G.Finite ∧ (∀ T ∈ G, (H).data.a T = β) ∧
      ∀ x : B.X, (H).pointOrbitRank x = β →
        (∃ T ∈ F, Secants.pair B x x ∈ (T : Set (B.product B).X)) →
        ∃ T ∈ G, x ∈ (T : Set B.X) := by
  letI := B.M.noetherian
  let D : Set B.X := (fun x => Secants.pair B x x) ⁻¹' ⋃ T ∈ F, (T : Set (B.product B).X)
  have hd : IsClosed D := (hF.isClosed_biUnion (fun T _ => T.isClosed)).preimage B.M.regular_diagonal.continuous
  let G := {T ∈ maximalMembers (inside D) | (H).data.a T = β}
  refine ⟨G, (finite_maximalMembers_inside hd).subset (fun _ h => h.1), fun _ h => h.2, ?_⟩
  rintro x hx ⟨Y, hY, hxy⟩
  have hx' : point x ∈ inside D := singleton_subset_iff.mpr (mem_iUnion₂.mpr ⟨Y, hY, hxy⟩)
  obtain ⟨T, hT, ht⟩ := exists_maximal_inside hd hx'
  refine ⟨T, ⟨hT, le_antisymm ?_ (((H).domain_isGreatest T).2 ⟨x, ht rfl, hx⟩)⟩, ht rfl⟩
  obtain ⟨y, hy, he⟩ := ((H).domain_isGreatest T).1
  obtain ⟨Z, hZ, hyz⟩ := mem_iUnion₂.mp (hT.1 hy)
  exact (((J).domain_isGreatest Z).2 ⟨Secants.pair B y y, hyz, he⟩).trans_eq (hM Z hZ)

/-- At individually maximal fibers of two fully moving simple
systems, a joint loss covered by the two horizontal inequalities
occurs on a finite union of members of the smaller joint rank. -/
theorem simple_match_cover
    (hf : U.V.FullMonodromyLie B.smooth s)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy s)))
    (hg : V.V.FullMonodromyLie B.smooth t)
    (ht : NoProperRationalIdeal (lieSpace (V.V.rational_algebraicMonodromy t))) :
    ∃ F : Set (Subvariety B.X), F.Finite ∧ (∀ T ∈ F, (H).data.a T = β) ∧
      ∀ (x : B.X) {p q : ℤ}, U.V.pointOrbitRank x = α → V.V.pointOrbitRank x = β →
        (H).pointOrbitRank x < U.V.pointOrbitRank x + V.V.pointOrbitRank x →
        U.V.PeriodCodimAt (B := B) x p → V.V.PeriodCodimAt (B := B) x q →
        min (pointHorizontalRank (B := B) U.V x) (pointHorizontalRank (B := B) V.V x) < p + q →
        min (pointHorizontalRank (B := B) U.V x) (pointHorizontalRank (B := B) V.V x) < U.V.pointOrbitRank x →
        ∃ T ∈ F, x ∈ (T : Set B.X) := by
  obtain ⟨F, _, hF, hM, hN⟩ := external_cover U V hf hs ht
  obtain ⟨G, hG, hg', hcov⟩ := diagonal_cover U V F hF fun T h => (hM T h).2
  refine ⟨G, hG, hg', ?_⟩
  intro x p q ha hb hl hp hq hh hk
  obtain ⟨he, hm⟩ := simple_match U V hf hs hg ht ha hb hl
  obtain ⟨Z, hZ, _, _, hr, h₁, h₂⟩ := exists_moving_match U V ha hb he hm hp hq hh
  have ht' : (J).data.a Z < α + β := by
    change (H).pointOrbitRank x = V.V.pointOrbitRank x at hm
    omega
  obtain ⟨⟨T, hT, hzt⟩, hj, _⟩ := hN x x Z ha hb hZ h₁ h₂ ht' (.inl (hk.trans_eq ha))
  exact hcov x hj ⟨T, hT, hzt hZ⟩

end
end ZilberPink.Coordinates.WeightedVariation
