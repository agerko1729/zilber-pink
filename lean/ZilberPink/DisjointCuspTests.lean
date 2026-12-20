import ZilberPink.DisjointCuspBelow
import ZilberPink.DisjointCuspCurve

/-!
# Testing curves in any modular power on three or four slots

Only independent projections of the given curve have to be tested.
For a four-slot projection only disjoint matches need testing.
-/

namespace ZilberPink.Legendre.DisjointCusp

open Set Coordinates Factors ModelObj TriangleCusp AffineLine
noncomputable section
variable {I : Type} [Finite I] {S : ModelObj} {f : I → S.X → Space twice}
    {W : WeightedVariation S.M 1} (P : Parameters W (values f))
    (hf : ∀ i, S.M.RegularInCharts line.M (f i)) {Y : Subvariety S.X}

def TestsThree (Y : Subvariety S.X) : Prop :=
  ∀ e : Fin 3 → I, let C := (select_regular hf e).imageClosure Y
    (joint 3).V.data.a C = 3 → (optima (joint 3).V.data.e (inside (C : Set (power 3).X))).Finite

def TestsFour (Y : Subvariety S.X) : Prop :=
  ∀ e : Fin 4 → I, let C := (select_regular hf e).imageClosure Y
    (joint 4).V.data.a C = 4 → (coincidences C).Finite

include P in
theorem finite_curve_of_tests (hd : sdim Y ≤ 1) (h₃ : TestsThree hf Y) (h₄ : TestsFour hf Y) :
    (optima W.V.data.e (inside (Y : Set S.X))).Finite := by
  classical
  by_cases ha : W.V.data.a Y ≤ 2
  · exact P.finite_optima_of_domain_le_two hf ha
  obtain ⟨x,hx,hh⟩ := (W.V.domain_isGreatest Y).1
  rw [P.rank] at hh
  let T (k : ℕ) := {e : Fin k → I // Free (values f x ∘ e)}
  have hA (e : T 3) : {y ∈ (Y : Set S.X) | Low (values f y ∘ e.val)}.Finite := by
    have hr := select_full Y hf e.val ⟨x,hx,e.property⟩
    let C := (select_regular hf e.val).imageClosure Y
    have hl : sdim C ≤ 1 := ((select_regular hf e.val).sdim_imageClosure_le Y).trans hd
    apply finite_selected Y hf e.val hd ⟨x,hx,fun h => ?_⟩
    · refine ((curve_iff (joint 3).V C hl).mp (h₃ e.val hr)).subset ?_
      rintro z ⟨hz,ht⟩
      have h := ht.rank
      refine ⟨hz,?_⟩
      rw [Variation.source_defect_sdim,hr,rank_ordinary]
      omega
    have h' := h.rank
    rw [e.property.rank,Nat.card_fin] at h'
    omega
  have hB (e : T 4) : {y ∈ (Y : Set S.X) | TwoPairs (values f y ∘ e.val)}.Finite := by
    exact finite_selected Y hf e.val hd ⟨x,hx,fun h => e.property.2 0 1 (by decide) h.1⟩
      (h₄ e.val (select_full Y hf e.val ⟨x,hx,e.property⟩))
  apply (curve_iff W.V Y hd).mpr
  refine ((finite_iUnion hA).union (finite_iUnion hB)).subset ?_
  rintro y ⟨hy,ht⟩
  letI := S.M.t1
  have hn : ZilberPink.point y ≠ Y := by
    intro he
    rw [←he,Variation.source_defect_sdim,S.point_dim,sub_zero,W.V.domain_point] at ht
    exact ht.false
  have he := sdim_strictMono S.smooth.1 (lt_of_le_of_ne (show ZilberPink.point y ≤ Y from singleton_subset_iff.mpr hy) hn)
  rw [S.point_dim] at he
  rw [P.rank,Variation.source_defect_sdim] at ht
  rcases exists_witness (u:=values f x) (v:=values f y) (by omega) (by omega) with ⟨e,h,k⟩ | ⟨e,h,k⟩
  · exact Or.inl (mem_iUnion.mpr ⟨⟨e,h⟩,hy,k⟩)
  exact Or.inr (mem_iUnion.mpr ⟨⟨e,h⟩,hy,k⟩)

def LargeEnvelope (Y : Subvariety S.X) : Prop :=
  ∀ k : ℕ, k = 3 ∨ k = 4 → ∀ e : Fin k → I, let C := (select_regular hf e).imageClosure Y
    (joint k).V.data.a C = k → sdim C = 1 → (k:ℤ) ≤ sdim ((stable k).envelope C) + 1

theorem finite_of_dim_lt_one {r : ℕ} (V : Variation S.M r) (h : sdim Y < 1) :
    (optima V.data.e (inside (Y : Set S.X))).Finite := by
  refine (finite_singleton Y).subset ?_
  intro Z hZ
  by_contra hn
  have ht := sdim_strictMono S.smooth.1 (lt_of_le_of_ne (show Z ≤ Y from hZ.1) hn)
  have hh : 0 ≤ sdim Z := Int.natCast_nonneg _
  omega

include P in
theorem finite_curve_of_large_projections (hd : sdim Y ≤ 1) (h : LargeEnvelope hf Y) :
    (optima W.V.data.e (inside (Y : Set S.X))).Finite := by
  have hfinite (k : ℕ) (hk : k = 3 ∨ k = 4) (e : Fin k → I)
      (ha : (joint k).V.data.a ((select_regular hf e).imageClosure Y) = k) :
      (optima (joint k).V.data.e (inside ((select_regular hf e).imageClosure Y : Set (power k).X))).Finite := by
    have hu := ((select_regular hf e).sdim_imageClosure_le Y).trans hd
    by_cases he : sdim ((select_regular hf e).imageClosure Y) = 1
    · exact ordinary_finite_curve k _ hu (ha.le.trans (h k hk e ha he))
    exact finite_of_dim_lt_one (joint k).V (by omega)
  exact finite_curve_of_tests P hf hd (hfinite 3 (Or.inl rfl)) (fun e ha =>
    finite_pairs_of_finite (((select_regular hf e).sdim_imageClosure_le Y).trans hd) ha (hfinite 4 (Or.inr rfl) e ha))

end
end ZilberPink.Legendre.DisjointCusp
