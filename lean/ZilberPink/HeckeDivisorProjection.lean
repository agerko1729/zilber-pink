import ZilberPink.HeckeDivisorMatches

/-!
# Detecting a rank drop on a projected divisor
-/

namespace ZilberPink.Legendre.HeckeDivisor

open Set Function Coordinates ModelObj Factors DisjointCusp AffineLine TriangleCusp
noncomputable section
variable {I : Type} {S : ModelObj} {f : I → S.X → Space twice} {Y Z : Subvariety S.X}
    (hf : ∀ i, S.M.RegularInCharts line.M (f i))

def image {k : ℕ} (e : Fin k → I) (Y : Subvariety S.X) := (select_regular hf e).imageClosure Y

def Eligible (Y Z : Subvariety S.X) : Prop :=
  (∀ e : Fin 3 → I, (joint 3).V.data.a (image hf e Y) = 3 → eligibleThree (image hf e Y) (image hf e Z)) ∧
  (∀ e : Fin 4 → I, (joint 4).V.data.a (image hf e Y) = 4 → eligibleFour (image hf e Y) (image hf e Z))

theorem image_low (e : Fin 3 → I) {v : I → ℂ} (hp : Pattern f Z v) (he : Low (v ∘ e)) :
    (joint 3).V.data.a (image hf e Z) ≤ 1 := by
  let h := select_regular hf e
  obtain ⟨t,ht,hm⟩ := (((joint 3).V.pullback h).domain_isGreatest Z).1
  have heq : (joint 3).V.pointOrbitRank (select f e t) = (joint 3).V.data.a (image hf e Z) :=
    hm.trans ((joint 3).V.pullback_ranks h (power 3).smooth Z).2
  rw [←heq,rank_ordinary,select_values]
  have hs : Pattern (f ∘ e) Z (v ∘ e) := ⟨fun i => hp.fixed (e i),fun i j => hp.curve (e i) (e j)⟩
  have ht' : (parameterClasses (values f t ∘ e)).ncard ≤ 1 := (hs.classes_le ht).trans he.rank
  exact_mod_cast ht'

private theorem edge_closure (e : Fin 4 → I) (i j : Fin 4) {B : Set PeriodSquare.Plane} (hB : IsClosed B)
    (hg : ∀ y ∈ (Z : Set S.X), edge f (e i) (e j) y ∈ B) :
    (image hf e Z : Set (power 4).X) ⊆ edge (origin.slot line 4) i j ⁻¹' B := by
  have hc := hB.preimage (edgeRegular (origin.slot_regular line 4) i j).continuous
  apply closure_minimal _ hc
  rintro _ ⟨y,hy,rfl⟩
  have ht (k) : origin.slot line 4 k (select f e y) = f (e k) y :=
    coord_injective (congrFun (select_values e y) k)
  change edge (origin.slot line 4) i j (select f e y) ∈ B
  simpa only [edge,ht] using hg y hy

theorem image_match (e : Fin 4 → I) {v : I → ℂ} (hp : Pattern f Z v) {i j : Fin 4}
    (he : PeriodMatch (v (e i)) (v (e j))) {x : (power 4).X} (hx : x ∈ (image hf e Z : Set (power 4).X)) :
    PeriodMatch (values (origin.slot line 4) x i) (values (origin.slot line 4) x j) := by
  obtain ⟨G,hr,hg⟩ := hp.curve _ _ he
  have hh := edge_closure hf e i j (B:=G.hull) G.variety.isClosed hg
  have h := PeriodSquare.Graph.match_of_mem_hull hr (hh hx)
  simpa only [edge,values] using h

theorem image_paired (e : Fin 4 → I) {v : I → ℂ} (hp : Pattern f Z v) (he : TwoPairs (v ∘ e)) :
    paired (image hf e Z) := fun _ hx => ⟨image_match hf e hp he.1 hx,image_match hf e hp he.2 hx⟩

variable {x : S.X} (hx : x ∈ (Y : Set S.X))
include hx in
theorem projected_three (e : Fin 3 → I) (he : Free (values f x ∘ e)) :
    Bound Y (fun Z => Eligible hf Y Z ∧ ∃ v, Pattern f Z v ∧ Low (v ∘ e)) := by
  have ha := select_full Y hf e ⟨x,hx,he⟩
  refine Bound.lift (select_regular hf e) (bound_three_eligible ha) ?_
  rintro Z _ ⟨hh,v,hp,hr⟩
  exact ⟨image_low hf e hp hr,hh.1 e ha⟩

include hx in
theorem projected_four (e : Fin 4 → I) (he : Free (values f x ∘ e)) :
    Bound Y (fun Z => Eligible hf Y Z ∧ ∃ v, Pattern f Z v ∧ TwoPairs (v ∘ e)) := by
  have ha := select_full Y hf e ⟨x,hx,he⟩
  refine Bound.lift (select_regular hf e) (bound_four_eligible ha) ?_
  rintro Z _ ⟨hh,v,hp,hr⟩
  exact ⟨image_paired hf e hp hr,hh.2 e ha⟩

theorem bound_eligible [Finite I] {W : WeightedVariation S.M 1} (P : Parameters W (values f)) (Y : Subvariety S.X) :
    Bound Y (fun Z => Eligible hf Y Z ∧ W.V.data.e Z < W.V.data.e Y) := by
  classical
  by_cases hl : W.V.data.a Y ≤ 2
  · obtain ⟨A,hA,hn,he⟩ := Variation.boundsDrops_of_finite (P.finite_optima_of_domain_le_two hf hl)
    exact ⟨A,hA,hn.not_ge,fun Z hZ _ ht => he Z hZ ht.2⟩
  obtain ⟨x,hx,hp,hr⟩ := P.domain_pattern hf Y
  let E (k : ℕ) := {e : Fin k → I // Free (values f x ∘ e)}
  choose A hA hAY hAZ using fun e : E 3 => projected_three hf hx e.val e.property
  choose B hB hBY hBZ using fun e : E 4 => projected_four hf hx e.val e.property
  obtain ⟨hc,hn⟩ := bounds_join (bounds_union (fun e => ⟨hA e,hAY e⟩))
    (bounds_union (fun e => ⟨hB e,hBY e⟩))
  refine ⟨_,hc,hn,fun Z hZ hd ⟨hE,he⟩ => ?_⟩
  have ht := sdim_strictMono S.smooth.1 (lt_of_le_of_ne hZ (fun hh => he.ne (congrArg W.V.data.e hh)))
  obtain ⟨y,_,hq,hs⟩ := P.domain_pattern hf Z
  simp only [Variation.source_defect_sdim,hr,hs] at he
  rcases exists_witness (u:=values f x) (v:=values f y) (by omega) (by omega) with ⟨e,h,k⟩ | ⟨e,h,k⟩
  · exact ((hAZ ⟨e,h⟩ Z hZ hd ⟨hE,_,hq,k⟩).trans (subset_iUnion A _)).trans subset_union_left
  exact ((hBZ ⟨e,h⟩ Z hZ hd ⟨hE,_,hq,k⟩).trans (subset_iUnion B _)).trans subset_union_right

end
end ZilberPink.Legendre.HeckeDivisor
