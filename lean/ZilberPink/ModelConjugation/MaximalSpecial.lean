import ZilberPink.Geometric.Positive
import ZilberPink.ModelConjugation.Orbits
import ZilberPink.MovingPeriods.Criterion

/-!
# Conjugating maximal proper special subvarieties

On members where every detecting period moves, monodromy detects
whether the Hodge orbit has full dimension. For maximal proper
special members outside a finite set, codimension gives the precise
loss of Hodge orbit dimension.
-/

namespace ZilberPink.Coordinates.Variation.DetectsMonodromy

open Set OrbitLoss ModelConjugation
open private ModelConjugation.maximal_iff from ZilberPink.ModelConjugation.Orbits
noncomputable section
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}
    {P : Subvariety B.X → Prop} (h : V.DetectsMonodromy (B:=B) z P)
local notation "E" => whole B.X
local notation "M" => maximalMembers (properSpecial (B:=B) V)

include h in
private theorem maximal_detected (Y : Subvariety B.X) :
    Y ∈ M ∧ P Y ↔ Y ∈ maximalMembers {Z | P Z ∧ V.restrictedMonodromyRank Z < V.monodromyOrbitRank z} := by
  let L := {Z | P Z ∧ V.restrictedMonodromyRank Z < V.monodromyOrbitRank z}
  have loss (Z) (hZ : Z ∈ properSpecial (B:=B) V) (hp : P Z) : Z ∈ L := by
    have := V.domain_lt_of_special_smooth B.smooth hZ.1 hZ.2
    have := V.orbit_loss_le_monodromy_loss Z z
    exact ⟨hp,by omega⟩
  have extend (Z) (hZ : Z ∈ L) : ∃ T ∈ properSpecial (B:=B) V, Z ≤ T := by
    obtain ⟨T,hT,hl,hr⟩ := V.exists_special_above B.smooth.1 Z
    refine ⟨T,⟨hT,lt_of_le_of_ne (le_whole T) ?_⟩,hl⟩
    rintro rfl
    exact hZ.2.ne (h.2 Z (V.domain_eq_smooth B.smooth hl hr.symm) hZ.1)
  constructor
  · rintro ⟨hY,hp⟩
    refine ⟨loss Y hY.1 hp, fun Z hZ hl => ?_⟩
    obtain ⟨T,hT,ht⟩ := extend Z hZ
    exact hY.2 T hT (hl.trans_le ht)
  intro hY
  obtain ⟨T,hT,hl⟩ := extend Y hY.1
  have he := hl.eq_or_lt.resolve_right (hY.2 T (loss T hT (h.mono hl hY.1.1)))
  exact ⟨⟨he.symm ▸ hT, fun Z hZ hz => hY.2 Z (loss Z hZ (h.mono hz.le hY.1.1)) hz⟩, hY.1.1⟩

include h in
/-- One field works for all maximal proper special members passing
the tests, even when this family is infinite. -/
theorem conjugate_maximal :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → Nonempty (Action B σ) ∧ ∀ (A : Action B σ) Y,
      (A.var Y ∈ M ∧ P (A.var Y) ↔ Y ∈ M ∧ P Y) ∧
      (Y ∈ M → P Y → V.data.a (A.var Y) = V.data.a Y) := by
  obtain ⟨I,hI,s,L,hL⟩ := h.1
  letI := hI
  obtain ⟨S,hS⟩ := conjugate_dimensions V
  obtain ⟨T,hT⟩ := parameters_all fun i => conjugate_dimensions (L i)
  obtain ⟨F,hF,hprop,hcover⟩ := h.special_cover E
  have typical (Y) (hY : Y ∈ M) (hp : P Y) (hn : Y ∉ F) :
      V.data.e Y = V.data.e E := by
    have hl := (V.data_bounds B.smooth).codim_le hY.1.1 (le_whole Y)
    have he : V.data.e Y ≤ V.data.e E := by
      rw [source_defect_sdim,source_defect_sdim]
      change sdim E - sdim Y ≤ V.data.a E - V.data.a Y at hl
      omega
    refine he.eq_or_lt.resolve_right fun ht => ?_
    obtain ⟨Z,hZ,hYZ⟩ := hcover Y (le_whole Y) hp (.inl ht)
    exact hn ((hYZ.eq_or_lt.resolve_right (hY.2 Z (hprop hZ).1)).symm ▸ hZ)
  letI := hF.to_subtype
  obtain ⟨R,hR⟩ := parameters_all fun Z : F => parameters_closed B Z.val.isClosed
  refine ⟨S ∪ T ∪ R,fun σ hσ => ?_⟩
  obtain ⟨hn,hd⟩ := hS σ (fun _ hc => hσ _ (by simp [hc]))
  have ht := hT σ (fun _ hc => hσ _ (by simp [hc]))
  refine ⟨hn,fun A Y => ?_⟩
  have fix (Z) (hZ : Z ∈ F) : A.var Z = Z :=
    SetLike.coe_injective (hR σ (hσ.mono Finset.subset_union_right) ⟨Z,hZ⟩ A)
  have hp (Z) : P (A.var Z) ↔ P Z := by
    rw [hL, hL]
    exact forall_congr' fun i => by rw [((ht i).2 A Z).2]
  have he : (A.var Y ∈ M ∧ P (A.var Y)) ↔ Y ∈ M ∧ P Y := by
    rw [maximal_detected h, maximal_detected h]
    exact ModelConjugation.maximal_iff A (fun Z => by simp only [mem_setOf_eq,hp,(hd A Z).1]) Y
  refine ⟨he,fun hY hP => ?_⟩
  by_cases hf : Y ∈ F
  · rw [fix Y hf]
  obtain ⟨hY',hP'⟩ := he.mpr ⟨hY,hP⟩
  have hf' : A.var Y ∉ F := fun ha => hf (A.var.injective (fix _ ha) ▸ ha)
  have hr := (typical _ hY' hP' hf').trans (typical Y hY hP hf).symm
  rw [source_defect_sdim,source_defect_sdim,A.sdim] at hr
  omega

end
end ZilberPink.Coordinates.Variation.DetectsMonodromy

/-!
## A sharper transport bound on the square

If the second projection lies in a tested maximal proper special
member, the Hodge orbit dimension lost there adds to the common
moving rank in the strict drop test.
-/

namespace ZilberPink.Coordinates.FrozenOne

open Set WeightedVariation ModelConjugation OrbitLoss
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)
local notation "E" => whole B.X
local notation "C" => B.product B
local notation "J" => W.externalPair (A := B) (B := B) W

def ProjectedMotion (P : Subvariety B.X → Prop) (u x : B.X) : Prop :=
  ∃ (Z : Subvariety (B.product B).X) (H : Subvariety B.X),
    Secants.pair B u x ∈ (Z : Set (B.product B).X) ∧
    (H = E ∨ H ∈ maximalMembers (properSpecial (B:=B) W.V) ∧ P H) ∧
    (∀ z ∈ (Z : Set (B.product B).X), z.snd ∈ (H : Set B.X)) ∧
    sdim E < sharedRank (B:=B) W Z + (W.V.data.a E - W.V.data.a H)

theorem increment_le_of_projection {u x : B.X} {Z : Subvariety (B.product B).X}
    {H : Subvariety B.X} (hz : Secants.pair B u x ∈ (Z : Set (B.product B).X))
    (hp : ∀ z ∈ (Z : Set (B.product B).X), z.snd ∈ (H : Set B.X)) :
    (W.V.frozenPair u).pointOrbitRank x - W.V.pointOrbitRank u ≤ W.V.data.a H - sharedRank (B:=B) W Z := by
  let L : WeightedVariation (B.product B).M w := pullback (B.M.regular_fst B.M) W
  let R : WeightedVariation (B.product B).M w := pullback (B.M.regular_snd B.M) W
  let T := L.plus R
  have ht := (MovingField.left L R).increment (B.product B).smooth
    (show point (Secants.pair B u x) ≤ Z from singleton_subset_iff.mpr hz)
  rw [Variation.domain_point,Variation.domain_point] at ht
  change (W.V.frozenPair u).pointOrbitRank x - W.V.pointOrbitRank u ≤ T.V.data.a Z - L.V.data.a Z at ht
  have hc := (Variation.plus_monodromy_bounds (B:=C) L R Z).2
  change T.V.data.a Z - T.V.restrictedMonodromyRank Z ≤
    L.V.data.a Z - L.V.restrictedMonodromyRank Z + (R.V.data.a Z - R.V.restrictedMonodromyRank Z) at hc
  obtain ⟨y,hy,he⟩ := (R.V.domain_isGreatest Z).1
  have hd : R.V.data.a Z ≤ W.V.data.a H := he.symm.trans_le ((W.V.domain_isGreatest H).2 ⟨y.snd,hp y hy,rfl⟩)
  change _ ≤ _ - (L.V.restrictedMonodromyRank Z + R.V.restrictedMonodromyRank Z - T.V.restrictedMonodromyRank Z)
  omega

variable {P : Subvariety B.X → Prop} {u x : B.X}

theorem SharedMotion.projected (h : SharedMotion (B:=B) W u x) : ProjectedMotion (B:=B) W P u x := by
  obtain ⟨Z,hz,hr⟩ := h
  exact ⟨Z,E,hz,.inl rfl,fun _ _ => mem_univ _,by simpa only [sub_self,add_zero] using hr⟩

theorem conjugate_projected_motion (hP : W.V.DetectsMonodromy (B:=B) u P) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) a b,
      ProjectedMotion (B:=B) W P a b → ProjectedMotion (B:=B) W P (A.e a) (A.e b) := by
  obtain ⟨S,hS⟩ := hP.conjugate_maximal
  obtain ⟨T,hT⟩ := conjugate_dimensions (B:=C) (J).V
  obtain ⟨U,hU⟩ := parameters_all fun b => parameters_map C B (Secants.regular_side B b)
  obtain ⟨I,hI⟩ := parameters_all fun b => invariant_monodromy (B:=C) (W.V.pullback (Secants.regular_side B b))
  refine ⟨S ∪ T ∪ U ∪ I,fun σ hσ A a b ⟨Z,H,hz,hH,hy,hr⟩ => ?_⟩
  obtain ⟨⟨D⟩,hD⟩ := hT σ (fun c hc => hσ c (by simp [hc]))
  have ht (i) := hU σ (fun c hc => hσ c (by simp [hc])) i D A
  have he : D.e (Secants.pair B a b) = Secants.pair B (A.e a) (A.e b) :=
    ProjectiveModel.Product.ext (ht true _) (ht false _)
  have hM := hI σ (hσ.mono Finset.subset_union_right)
  have hR : sharedRank (B:=B) W (D.var Z) = sharedRank (B:=B) W Z :=
    congrArg₂ (· - ·) (congrArg₂ (· + ·) (hM true D Z) (hM false D Z)) (hD D Z).1
  rcases hH with rfl | ⟨h,h'⟩
  · exact ⟨D.var Z,E,he ▸ (D.mem Z _).mpr hz,.inl rfl,fun _ _ => mem_univ _,hR.symm ▸ hr⟩
  have ha := (hS σ (fun c hc => hσ c (by simp [hc]))).2 A H
  refine ⟨D.var Z,A.var H,he ▸ (D.mem Z _).mpr hz,.inr (ha.1.mpr ⟨h,h'⟩),?_,by rwa [hR,ha.2 h h']⟩
  rintro _ ⟨y,hz',rfl⟩
  rw [show (D.e y).snd = A.e y.snd from ht false y]
  exact (A.mem H _).mpr (hy y hz')

end
end ZilberPink.Coordinates.FrozenOne

namespace ZilberPink.Coordinates.BKU
open Set FrozenOne ModelConjugation ConjugateCount
noncomputable section
variable {B : ModelObj} (W : WeightedVariation B.M 0) (u : B.X)
local notation "E" => whole B.X

/-- The transport clause in `AnchoredArithmetic` can omit pairs passing
the strict drop test with a projected Hodge rank loss. -/
theorem transport_iff_except_projected {P : Subvariety B.X → Prop}
    (hP : W.V.DetectsMonodromy (B:=B) u P) (hf : W.V.FullMonodromyLie B.smooth u) :
    TransportFrom (W.V.frozenPair u) E (transportPoints (B:=B) W u) ↔
      TransportFrom (W.V.frozenPair u) E {x ∈ reciprocal (B:=B) W u | ¬ProjectedMotion (B:=B) W P u x} := by
  constructor
  · rintro ⟨S,hS⟩
    exact ⟨S,fun σ hσ s hs x hx => hS σ hσ s hs x ⟨hx.1,fun h => hx.2 (h.projected W)⟩⟩
  rintro ⟨S,hS⟩
  obtain ⟨T,hT⟩ := conjugate_projected_motion W hP
  obtain ⟨K,hK⟩ := parameters_closed B (point u).isClosed
  refine ⟨S ∪ T ∪ K,fun σ hσ s hs x hx hy => ?_⟩
  by_cases h : ProjectedMotion (B:=B) W P u x
  · let A := Action.ofField hs
    have hu : A.e u = u := (hK σ (fun c hc => hσ c (by simp [hc])) A).le (mem_image_of_mem _ rfl)
    obtain ⟨Z,H,hz,_,ht,hr⟩ := hT σ (fun c hc => hσ c (by simp [hc])) A u x h
    rw [hu] at hz
    have hi := increment_le_of_projection (B:=B) W hz ht
    rw [Variation.source_defect_point,defect_of_full W u hf]
    change (W.V.frozenPair u).pointOrbitRank (A.e x) < _
    omega
  exact hS σ (fun c hc => hσ c (by simp [hc])) s hs x ⟨hx.1,h⟩ hy

end
end ZilberPink.Coordinates.BKU
