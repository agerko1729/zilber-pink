import ZilberPink.DisjointCuspQuad

/-!
# Finitely many divisors of smaller defect
-/

namespace ZilberPink.Legendre.DisjointCusp

open Set Coordinates Factors AffineLine TriangleCusp
noncomputable section
variable {S : ModelObj} {Y : Subvariety S.X}

theorem Bound.finite {Q : Subvariety S.X → Prop} (h : Bound Y Q) :
    {Z | Z ≤ Y ∧ sdim Y ≤ sdim Z + 1 ∧ Q Z}.Finite := by
  letI := S.M.noetherian
  obtain ⟨A,hA,hn,h⟩ := h
  refine (finite_maximalMembers_inside (Y.isClosed.inter hA)).subset ?_
  rintro Z ⟨hz,hd,hq⟩
  refine ⟨subset_inter hz (h Z hz hd hq),fun W hw hlt => ?_⟩
  have hl : W ≤ Y := hw.trans inter_subset_left
  have hr : W ≠ Y := fun he => hn (he ▸ hw.trans inter_subset_right)
  have h₁ := sdim_strictMono S.smooth.1 (lt_of_le_of_ne hl hr)
  have h₂ := sdim_strictMono S.smooth.1 hlt
  omega

variable {I : Type} [Finite I] {f : I → S.X → Space twice} {W : WeightedVariation S.M 1}
    (P : Parameters W (values f)) (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (hi : Function.Injective (values f))
include P hf hi

theorem bound_divisors (hd : W.V.data.e Y ≤ 1) : Bound Y (fun Z => W.V.data.e Z < W.V.data.e Y) := by
  classical
  by_cases hl : W.V.data.a Y ≤ 2
  · obtain ⟨A,hA,hn,he⟩ := Variation.boundsDrops_of_finite (P.finite_optima_of_domain_le_two hf hl)
    exact ⟨A,hA,hn.not_ge,fun Z hZ _ ht => he Z hZ ht⟩
  obtain ⟨x,hx,hp,hr⟩ := P.domain_pattern hf Y
  have hu : ((parameterClasses (values f x)).ncard:ℤ) ≤ sdim Y+1 := by
    rw [Variation.source_defect_sdim,hr] at hd
    omega
  let E (k : ℕ) := {e : Fin k → I // Free (values f x ∘ e)}
  choose A hA hAY hAZ using fun e : E 3 => select_triple hf hi hx hp hu e.val e.property
  choose B hB hBY hBZ using fun e : E 4 => select_quad hf hi hx hp hu e.val e.property
  obtain ⟨hc,hn⟩ := bounds_join (bounds_union (fun e => ⟨hA e,hAY e⟩))
    (bounds_union (fun e => ⟨hB e,hBY e⟩))
  refine ⟨_,hc,hn,fun Z hZ hd he => ?_⟩
  have ht := sdim_strictMono S.smooth.1 (lt_of_le_of_ne hZ (fun hh => he.ne (congrArg W.V.data.e hh)))
  obtain ⟨y,_,hq,hs⟩ := P.domain_pattern hf Z
  simp only [Variation.source_defect_sdim,hr,hs] at he
  rcases exists_witness (u:=values f x) (v:=values f y) (by omega) (by omega) with ⟨e,h,k⟩ | ⟨e,h,k⟩
  · exact ((hAZ ⟨e,h⟩ Z hZ hd ⟨_,hq,k⟩).trans (subset_iUnion A _)).trans subset_union_left
  exact ((hBZ ⟨e,h⟩ Z hZ hd ⟨_,hq,k⟩).trans (subset_iUnion B _)).trans subset_union_right

theorem finite_divisors (hd : W.V.data.e Y ≤ 1) :
    {Z | Z ≤ Y ∧ sdim Y ≤ sdim Z + 1 ∧ W.V.data.e Z < W.V.data.e Y}.Finite :=
  (bound_divisors P hf hi hd).finite

end
end ZilberPink.Legendre.DisjointCusp
