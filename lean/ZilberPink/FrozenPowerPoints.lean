import ZilberPink.FrozenPowerInputs

/-! A single frozen fiber at a time suffices for the generic point bound. -/

namespace ZilberPink.Coordinates.ShortPower

open Set Function ModelObj WeightedVariation
noncomputable section

variable {A B : ModelObj} {w : ℤ} {d : ℕ}


open FrozenOne

theorem point_bound_of_pairs (U C : WeightedVariation A.M w) (hc : C.V.data.p (whole A.X) = 0)
    (h : ∀ x, (U.V.frozenPair x).OpenPointBound) : (U.plus C).V.OpenPointBound := by
  let z := Classical.arbitrary A.X
  let I := range (kernel C U z)
  letI : Finite I := (kernel_finite C U z).to_subtype
  choose f hf using fun i : I => i.property
  choose O ho hn hb using fun i => h (f i)
  have hne : (⋂ i,O i).Nonempty := by
    by_contra he
    have he' : ∀ t ∈ (whole A.X : Set A.X), ∃ i, t ∈ (O i)ᶜ :=
      fun t _ => not_forall.mp fun hh => he ⟨t,mem_iInter.mpr hh⟩
    obtain ⟨i,hi⟩ := Cover.one_member (whole A.X).isIrreducible _ (fun i => (ho i).isClosed_compl) he'
    obtain ⟨t,ht⟩ := hn i
    exact hi (mem_univ t) ht
  refine ⟨_,isOpen_iInter_of_finite ho,hne,fun y hy => ?_⟩
  let i : I := ⟨kernel C U z y,mem_range_self y⟩
  have he : kernel C U z (f i) ≤ kernel C U z y := (hf i).le
  have hs := rank_eq C U z he (show y ∈ (point y : Set A.X) from rfl)
  have ht := rank_le C U z (f i) (whole A.X)
  have hm := (triple_representation C U z hc (f i)).increment A.smooth (le_whole (point y))
  have hr : (pair U (f i)).V.data.a (whole A.X) - (pair U (f i)).V.pointOrbitRank y ≤ sdim (whole A.X) :=
    hb i y (mem_iInter.mp hy i)
  rw [Variation.domain_point,Variation.domain_point] at hs hm
  omega

variable {r : ℕ} {V : Variation A.M r}

theorem inputs_of_immersive_points
    (h : ∀ (C : ModelObj) (f : C.X → A.X) (hf : C.M.RegularInCharts A.M f), sdim (whole C.X) ≤ d →
      (V.pullback hf).data.p (whole C.X) = sdim (whole C.X) → (V.pullback hf).OpenPointBound) : Inputs d V := by
  apply inputs_iff.mpr
  intro C f hf hd
  let W := V.pullback hf
  apply PointExcess.finite_of_not_dense (V:=W)
  intro Y hp he
  obtain ⟨P⟩ := C.exists_smoothPiece Y
  have hh : sdim (whole P.B.X) ≤ d := by
    rw [P.dimension_of_whole]
    exact ((sdim_strictMono C.smooth.1).monotone (le_whole Y)).trans hd
  have hP : (W.pullback P.regular).data.p (whole P.B.X) = sdim (whole P.B.X) := by
    rw [W.pullback_period P.regular C.smooth,P.image_of_whole,hp,P.dimension_of_whole]
  have hm : (W.pullback P.regular).OpenPointBound := h P.B _ (hf.comp P.regular) hh hP
  obtain ⟨O,ho,⟨u,hu⟩,hO⟩ := hm
  obtain ⟨S,hS,rfl⟩ := P.embedding.isInducing.isOpen_iff.mp ho
  have hy : P.val u ∈ P.U ∩ (Y : Set C.X) := P.range_val ▸ mem_range_self u
  obtain ⟨t,⟨ht,ht'⟩,hY,_,hv⟩ := mem_closure_iff.mp (he hy.2) (S ∩ P.U) (hS.inter P.isOpen) ⟨hu,hy.1⟩
  obtain ⟨x,rfl⟩ := P.range_val.symm ▸ (show t ∈ P.U ∩ (Y : Set C.X) from ⟨ht',hY⟩)
  have hb := hO x ht
  rw [(W.pullback_ranks P.regular C.smooth _).2,P.image_of_whole,W.pullback_pointOrbitRank,P.dimension_of_whole] at hb
  rw [Variation.source_defect_sdim] at hv
  omega

end
end ZilberPink.Coordinates.ShortPower
