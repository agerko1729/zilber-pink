import ZilberPink.TriangleCuspMoving
import ZilberPink.ArithmeticGainCylinder
import ZilberPink.EllipticFactorSquare

/-!
# Projection to a pair of elliptic coordinates of a surface

If the projected surface has smaller dimension, the rank-two
theorem bounds every drop. Otherwise the projection contracts
positive-dimensional subvarieties only in a proper closed subset.
-/

namespace ZilberPink.Legendre.TriangleCusp

open Set Coordinates Factors AffineLine PeriodSquare
noncomputable section

private def axes : Fin 2 → Plane → Space twice := ![fun x => x.fst,fun x => x.snd]
private def axes_parameters : Parameters weightedPair (values axes) := by
  have he : values axes = coords := by funext x i; fin_cases i <;> rfl
  rw [he]
  exact factors

private theorem axes_regular (i : Fin 2) : M.RegularInCharts L (axes i) := by
  fin_cases i
  · exact L.regular_fst L
  exact L.regular_snd L

variable {S : ModelObj} {I : Type} {f : I → S.X → Space twice} {Y : Subvariety S.X}

private theorem fixed_of_not_moves {i : I} (h : S.M.RegularInCharts L (f i)) (hn : ¬ Moves f i Y) :
    ∃ b, ∀ x ∈ (Y : Set S.X), f i x = b := by
  unfold Moves at hn
  push Not at hn
  obtain ⟨c,hc⟩ := hn
  let D : Set (Space twice) := coord ⁻¹' {x | x ≠ 0 ∧ x ≠ 1 ∧ jInvariant x = c}
  letI := L.t1
  letI : Finite D := ((finite_jInvariant_fiber c).preimage coord_injective.injOn).to_subtype
  obtain ⟨u,hu⟩ := Cover.one_member Y.isIrreducible (fun u : D => f i ⁻¹' {u.val})
    (fun _ => isClosed_singleton.preimage h.continuous) (by
      intro x hx
      have ht : coord (f i x) ≠ 0 ∧ coord (f i x) ≠ 1 := by simpa [twice] using coord_notMem (f i x)
      exact ⟨⟨f i x,ht.1,ht.2,hc hx⟩,rfl⟩)
  exact ⟨u,hu⟩

variable (hf : ∀ i, S.M.RegularInCharts L (f i)) (i j : I)
include hf

theorem edgeRegular : S.M.RegularInCharts M (edge f i j) := (hf i).segreMk (hf j)

private theorem moves_of_full (h : (edgeRegular hf i j).imageClosure Y = whole Plane) : Moves f i Y := by
  by_contra hn
  obtain ⟨b,hb⟩ := fixed_of_not_moves (hf i) hn
  have he : (edgeRegular hf i j).imageClosure Y ≤ verticalCurve b := by
    refine closure_minimal ?_ (verticalCurve b).isClosed
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hb x hx,mem_univ _⟩
  rw [h] at he
  obtain ⟨a,ha⟩ := surjective_jMap (of (jInvariant (coord b) + 1) (by simp))
  have ht : a = b := (he (show (⟨a,b⟩ : Plane) ∈ (whole Plane : Set Plane) from mem_univ _)).1
  have hh : jInvariant (coord a) = jInvariant (coord b) + 1 := congrArg coord ha
  rw [ht] at hh
  exact one_ne_zero (add_eq_left.mp hh.symm)

theorem moves_or_moves (hy : sdim Y = 2) (h : (edgeRegular hf i j).imageClosure Y = whole Plane)
    {Z : Subvariety S.X} (hz : Z ≤ Y) (hp : 0 < sdim Z)
    (he : ¬ (Z : Set S.X) ⊆ (edgeRegular hf i j).exceptional Y) : Moves f i Z ∨ Moves f j Z := by
  by_contra! hn
  obtain ⟨b,hb⟩ := fixed_of_not_moves (hf i) hn.1
  obtain ⟨c,hc⟩ := fixed_of_not_moves (hf j) hn.2
  letI := M.t1
  let g := edgeRegular hf i j
  let t : Plane := ⟨b,c⟩
  have ht : g.imageClosure Z ≤ ZilberPink.point t := by
    refine closure_minimal ?_ (ZilberPink.point t).isClosed
    rintro _ ⟨x,hx,rfl⟩
    exact ProjectiveModel.Product.ext (hb x hx) (hc x hx)
  obtain ⟨U,_,hu,_,hd⟩ := g.liftsDimensions_of_not_subset Y Z hz he (g.imageClosure Y)
    (closure_mono (image_mono hz)) le_rfl
  have hU := (sdim_strictMono S.smooth.1).monotone hu
  have hT := (sdim_strictMono smooth_plane.1).monotone ht
  rw [plane.point_dim] at hT
  rw [h,dim_plane] at hd
  omega

variable [Finite I] {W : WeightedVariation S.M 1} (P : Parameters W (values f))
    (hi : Function.Injective (values f))
include P hi

theorem full_pair_or_bounds (hd : W.V.data.e Y ≤ 1)
    (hx : ∃ x ∈ (Y : Set S.X), values f x i ∉ exceptional ∧ values f x j ∉ exceptional ∧
      ¬ PeriodMatch (values f x i) (values f x j)) :
    ((edgeRegular hf i j).imageClosure Y = whole Plane ∧ Moves f i Y) ∨ W.V.BoundsDrops Y := by
  let g := edgeRegular hf i j
  let B := g.imageClosure Y
  by_cases he : B = whole Plane
  · exact Or.inl ⟨he,moves_of_full hf i j he⟩
  have hh := sdim_strictMono smooth_plane.1 (lt_of_le_of_ne (le_whole B) he)
  rw [dim_plane] at hh
  have hlow : 2 ≤ PeriodSquare.pair.data.a B := by
    obtain ⟨x,hx,h₁,h₂,h₃⟩ := hx
    have hm := (PeriodSquare.pair.domain_isGreatest B).2 ⟨edge f i j x,subset_closure ⟨x,hx,rfl⟩,rfl⟩
    by_contra! hn
    have hu : PeriodSquare.pair.pointOrbitRank (edge f i j x) ≤ 1 := by omega
    rw [pointRank_eq,pairRank_le_one_iff] at hu
    exact h₃ ((hu.resolve_left h₁).resolve_left h₂)
  have htop : weightedPair.V.data.a B ≤ 2 := (PeriodSquare.pair.domain_mono (le_whole B)).trans_eq PeriodSquare.domain
  have hp : ∀ Z : Subvariety S.X, weightedPair.V.data.e (g.imageClosure Z) ≤ W.V.data.e Z := by
    intro Z
    exact P.projection_defect (D:=plane) g hf (fun _ _ h => hi (Prod.mk.inj h).2) ![i,j]
      (fun _ k => by fin_cases k <;> rfl) axes_parameters Z
  refine Or.inr (Variation.boundsDrops_of_projection (D:=plane) g (fun Z _ => hp Z) ?_
    (Variation.boundsDrops_of_finite (B:=plane) (axes_parameters.finite_optima_of_domain_le_two (S:=plane) axes_regular htop)))
  change W.V.data.e Y ≤ PeriodSquare.pair.data.a B - sdim B
  omega

end
end ZilberPink.Legendre.TriangleCusp
