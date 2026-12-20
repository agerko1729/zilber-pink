import ZilberPink.TriangleCuspProjection
import ZilberPink.TriangleCuspGain

/-!
# Positive-dimensional drops on elliptic surfaces of orbit dimension three

Select three independent representatives. Away from a proper closed
set, among any two slots at least one must vary on a curve. Taking a
pair of varying slots, the common cusp argument bounds the curves of
orbit dimension at most one.
-/

namespace ZilberPink.Legendre.TriangleCusp

open Set Coordinates AffineLine Factors
noncomputable section
variable {I : Type} [Finite I]

theorem exists_three {u : I → ℂ} (h : (parameterClasses u).ncard = 3) :
    ∃ e : Fin 3 → I, (∀ i, u (e i) ∉ exceptional) ∧ ∀ i j, i ≠ j → ¬ PeriodMatch (u (e i)) (u (e j)) := by
  classical
  let C := parameterClasses u
  letI : Fintype C := Fintype.ofFinite C
  let g : Fin 3 ≃ C := ((Fintype.equivFin C).trans
    (finCongr (show Fintype.card C = 3 by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]; exact h))).symm
  choose e hn he using (show ∀ i : Fin 3, ∃ j, u j ∉ exceptional ∧
    {k | PeriodMatch (u j) (u k)} = (g i).val from fun i => (g i).property)
  refine ⟨e,hn,fun i j hij hm => hij (g.injective (Subtype.ext ?_))⟩
  rw [← he i,← he j]
  exact (same_class_iff (periods u) _ _).mpr hm

variable {S : ModelObj} {f : I → S.X → Space twice} {W : WeightedVariation S.M 1}
    (P : Parameters W (values f)) (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (hi : Function.Injective (values f)) {Y : Subvariety S.X}

include P hf hi

theorem surface_positive_drops (hd : sdim Y = 2) (ha : W.V.data.a Y = 3) :
    W.V.BoundsPositiveDrops Y := by
  classical
  by_cases hb : W.V.BoundsDrops Y
  · exact hb.positive
  obtain ⟨x,hx,he⟩ := (W.V.domain_isGreatest Y).1
  rw [P.rank,ha] at he
  obtain ⟨e,he,hn⟩ := exists_three (u:=values f x) (by omega)
  have hlow : W.V.data.e Y ≤ 1 := by rw [Variation.source_defect_sdim,ha,hd]; decide
  have h (i j) (hij : i ≠ j) :
      (edgeRegular hf (e i) (e j)).imageClosure Y = whole PeriodSquare.Plane ∧ Moves f (e i) Y :=
    (full_pair_or_bounds hf (e i) (e j) P hi hlow ⟨x,hx,he i,he j,hn i j hij⟩).resolve_right hb
  let T := {t : Fin 3 → Fin 3 // Function.Injective t}
  have hK (t : T) : ∃ D : Set S.X, IsClosed D ∧ ¬ (Y : Set S.X) ⊆ D ∧ ∀ Z ≤ Y,
      0 < sdim Z → W.V.data.a Z ≤ 1 → ¬ (Z : Set S.X) ⊆ D →
        (Moves f (e (t.val 0)) Z ↔ ¬ Moves f (e (t.val 1)) Z) := by
    let b := e ∘ t.val
    let g := f ∘ b
    have hg : ∀ j, S.M.RegularInCharts line.M (g j) := fun _ => hf _
    obtain ⟨D,hD,hdy,hc⟩ := bounds_along_two hg hd.le (h _ _ (t.property.ne (show (2:Fin 3) ≠ 0 by decide))).2
      (fun i j hij => ⟨x,hx,hn _ _ (t.property.ne hij)⟩)
    let p := edgeRegular hf (b 0) (b 1)
    obtain ⟨hM,hm⟩ := bounds_join ⟨hD,hdy⟩ ⟨isClosed_closure,(p.exceptional_lt Y).not_ge⟩
    refine ⟨D ∪ p.exceptional Y,hM,hm,fun Z hZ hh ha he' => ?_⟩
    have hu : Moves f (b 0) Z ∨ Moves f (b 1) Z :=
      moves_or_moves hf _ _ hd (h _ _ (t.property.ne (show (0:Fin 3) ≠ 1 by decide))).1 hZ hh
        (fun h => he' (h.trans subset_union_right))
    have hv (y : S.X) (hy : y ∈ (Z : Set S.X)) : (parameterClasses (values g y)).ncard ≤ 1 := by
      obtain ⟨k,_,hk,_⟩ := exists_relative_representatives (values f y) b
      have hy' := (W.V.domain_isGreatest Z).2 ⟨y,hy,rfl⟩
      rw [P.rank] at hy'
      change (parameterClasses (values f y ∘ b)).ncard ≤ 1
      omega
    exact ⟨fun h₁ h₂ => he' ((hc Z hZ h₁ h₂ hv).trans subset_union_left),fun ht => hu.resolve_right ht⟩
  choose D hD hdy hg using hK
  let K := ⋃ t, D t
  obtain ⟨hk,hn⟩ := bounds_union (fun t => ⟨hD t,hdy t⟩)
  refine ⟨(Y : Set S.X) ∩ K,Y.isClosed.inter hk,lt_of_le_of_ne inter_subset_left
    (fun he => hn (he.ge.trans inter_subset_right)),fun Z hz hl ht => subset_inter hz ?_⟩
  by_contra he
  have hu := sdim_strictMono S.smooth.1 (lt_of_le_of_ne hz (fun h => ht.ne (congrArg W.V.data.e h)))
  have hlow' : W.V.data.a Z ≤ 1 := by simp only [Variation.source_defect_sdim] at ht; omega
  have hw (t : T) := hg t Z hz hl hlow' (fun h => he (h.trans (subset_iUnion D t)))
  have h₀ : Moves f (e 0) Z ↔ ¬ Moves f (e 1) Z := hw ⟨id,Function.injective_id⟩
  have h₁ : Moves f (e 0) Z ↔ ¬ Moves f (e 2) Z := hw ⟨![0,2,1],by decide⟩
  have h₂ : Moves f (e 1) Z ↔ ¬ Moves f (e 2) Z := hw ⟨![1,2,0],by decide⟩
  tauto

end
end ZilberPink.Legendre.TriangleCusp
