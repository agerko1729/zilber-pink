import ZilberPink.TriangleCuspFrozen
import ZilberPink.IsogenyHeightIndex

/-!
# Countable remainder for modular triples of orbit dimension at most one

Graphs not contained in the hypersurface contribute only countably
many points. The other graphs obey the uniform cusp bounds.
-/

namespace ZilberPink.Legendre.TriangleCusp

open CM Set Filter Coordinates Factors TopologicalSpace PlaneGraph
open scoped Topology
noncomputable section

private theorem countable_of_isolated {C : Set ℂ}
    (h : ∀ t ∈ C, ∀ᶠ z in 𝓝[≠] t, z ∉ C) : C.Countable := by
  letI : DiscreteTopology C := by
    refine discreteTopology_subtype_iff'.mpr fun t ht => ?_
    obtain ⟨O,hs,ho,ht'⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h t ht))
    refine ⟨O,ho,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨ht',ht⟩)⟩
    rintro z ⟨hz,hc⟩
    by_contra he
    exact hs hz he hc
  exact separableSpace_iff_countable.mp inferInstance

private theorem countable_off_identities {I : Type} [Countable I] (G : I → ℂ → Vec 3)
    (ha : ∀ i, AnalyticOnNhd ℂ (G i) {z | 0 < z.im}) (P : Pol) :
    ∃ K : Set ℂ, K.Countable ∧ ∀ (i : I) (z : ℂ), 0 < z.im → MvPolynomial.eval (G i z) P = 0 →
      G i z 0 ∉ K → ∀ w : ℂ, 0 < w.im → MvPolynomial.eval (G i w) P = 0 := by
  let U := {z : ℂ | 0 < z.im}
  let E := fun i => {z ∈ U | MvPolynomial.eval (G i z) P = 0 ∧ ∃ w ∈ U, MvPolynomial.eval (G i w) P ≠ 0}
  have hc (i : I) : (E i).Countable := by
    have hg : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (G i z) P) U :=
      fun z hz => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (ha i z hz)) P
    apply countable_of_isolated
    rintro z ⟨hz,_,w,hw,hn⟩
    rcases (hg z hz).eventually_eq_zero_or_eventually_ne_zero with he | he
    · exact (hn (hg.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
        (convex_halfSpace_im_gt 0).isPreconnected hz he hw)).elim
    exact he.mono (fun _ ht h => ht h.2.1)
  let K := ⋃ i, (fun z => G i z 0) '' E i
  refine ⟨K,countable_iUnion (fun i => (hc i).image _),fun i z hz he hn w hw => ?_⟩
  by_contra ht
  exact hn (mem_iUnion.mpr ⟨i,z,⟨hz,he,w,hw,ht⟩,rfl⟩)

private abbrev PosM := {A : MatZ // 0 < A.det}

private theorem triple_analytic (A B : PosM) :
    AnalyticOnNhd ℂ (triple (frac A.val) (frac B.val)) {z | 0 < z.im} := by
  intro z hz
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact (Delta.modular_J.analytic z hz).add analyticAt_const
  · exact ((Delta.modular_J.analytic _ (frac_pos A.property hz)).comp (analytic_frac A.property hz)).add analyticAt_const
  exact ((Delta.modular_J.analytic _ (frac_pos B.property hz)).comp (analytic_frac B.property hz)).add analyticAt_const

private theorem frozen_analytic (A : PosM) (b : ℂ) :
    AnalyticOnNhd ℂ (freeze b ∘ triple (frac A.val) (frac A.val)) {z | 0 < z.im} := by
  intro z hz
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact analyticAt_pi_iff.mp (triple_analytic A A z hz) 0
  · exact analyticAt_pi_iff.mp (triple_analytic A A z hz) 1
  exact analyticAt_const

private theorem exists_frac {u : Fin 3 → ℂ} (hu : ∀ i, u i ∉ twice)
    (ha : (parameterClasses u).ncard ≤ 1) {i j : Fin 3} (hi : u i ∉ exceptional) (hj : u j ∉ exceptional) :
    ∃ A : PosM, frac A.val (periods u i) = periods u j := by
  have hm : PeriodMatch (u i) (u j) := (same_class_iff (periods u) i j).mp
    ((ncard_le_one (toFinite _)).mp ha _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩)
  obtain ⟨n,hn,h⟩ := (IsogenyHeight.periodMatch_iff_correspondence (hu i) (hu j)).mp hm
  have hg (k) := (Patch.pick (u k)).positive_value (mem_pick (hu k))
  rw [← Delta.J_patch _ (mem_pick (hu i)),← Delta.J_patch _ (mem_pick (hu j))] at h
  obtain ⟨A,hA,hf⟩ := (correspondence_iff_frac hn (hg i) (hg j)).mp h
  exact ⟨⟨A,hA.symm ▸ Nat.cast_pos.mpr hn⟩,hf⟩

theorem countable_remainder (P : Pol) (hp : P ≠ 0) :
    ∃ (K D : Set ℂ) (H : Set ℕ), K.Countable ∧ D.Finite ∧ H.Finite ∧ ∀ u : Fin 3 → ℂ,
      (∀ i, u i ∉ twice) → (parameterClasses u).ncard ≤ 1 → MvPolynomial.eval (jInvariant ∘ u) P = 0 →
      jInvariant (u 0) ∉ K → jInvariant (u 1) ∉ K →
      jInvariant (u 2) ∈ D ∨ ∃ i j : Fin 3, i ≠ j ∧ ∃ N ∈ H, 0 < N ∧ Correspondence N (jInvariant (u i)) (jInvariant (u j)) := by
  letI : Countable MatZ := (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
  letI : Countable exceptional := countable_exceptional.to_subtype
  obtain ⟨K,hK,hk⟩ := countable_off_identities
    (fun A : PosM × PosM => triple (frac A.1.val) (frac A.2.val)) (fun A => triple_analytic A.1 A.2) P
  obtain ⟨L,hL,hl⟩ := countable_off_identities
    (fun A : PosM × exceptional => freeze (jInvariant A.2.val) ∘ triple (frac A.1.val) (frac A.1.val))
    (fun A => frozen_analytic A.1 (jInvariant A.2.val)) P
  obtain ⟨H,hH,hh⟩ := finite_pair_correspondences P hp
  obtain ⟨D,hD,hd⟩ := finite_frozen_correspondences P hp
  refine ⟨jInvariant '' exceptional ∪ (K ∪ L),D,H ∪ Iic (width P),
    (countable_exceptional.image _).union (hK.union hL),hD,hH.union (finite_Iic _),fun u hu ha he hn hn' => ?_⟩
  have h₀ : u 0 ∉ exceptional := fun h => hn (Or.inl ⟨_,h,rfl⟩)
  have h₁ : u 1 ∉ exceptional := fun h => hn' (Or.inl ⟨_,h,rfl⟩)
  let z := periods u 0
  have hz : 0 < z.im := (Patch.pick _).positive_value (mem_pick (hu 0))
  have hu' (i) : Andre.j (periods u i) = jInvariant (u i) := Delta.J_patch _ (mem_pick (hu i))
  obtain ⟨A,hA⟩ := exists_frac hu ha h₀ h₁
  have hy : Andre.j (frac A.val z) = jInvariant (u 1) := (congrArg Andre.j hA).trans (hu' 1)
  by_cases hc : u 2 ∈ exceptional
  · let b := jInvariant (u 2)
    let B : PosM × exceptional := (A,⟨u 2,hc⟩)
    have heq : freeze b (triple (frac A.val) (frac A.val) z) = jInvariant ∘ u := by
      funext i
      fin_cases i
      · exact hu' 0
      · exact hy
      rfl
    have hval := hl B z hz (show MvPolynomial.eval (freeze b (triple (frac A.val) (frac A.val) z)) P = 0 by rwa [heq])
      (show Andre.j z ∉ L from fun h => hn (Or.inr (Or.inr (hu' 0 ▸ h))))
    rcases hd A b A.property (by rintro _ ⟨w,hw,rfl⟩; exact hval w hw) with h | ⟨n,hn,hm,h⟩
    · exact Or.inl h
    refine Or.inr ⟨0,1,by decide,n,Or.inr hm,hn,?_⟩
    rw [←hu' 0,←hy]
    exact h _ ⟨z,hz,rfl⟩
  obtain ⟨B,hB⟩ := exists_frac hu ha h₀ hc
  have heq : triple (frac A.val) (frac B.val) z = jInvariant ∘ u := by
    funext i
    fin_cases i
    · exact hu' 0
    · exact hy
    exact (congrArg Andre.j hB).trans (hu' 2)
  have hval := hk (A,B) z hz (show MvPolynomial.eval (triple (frac A.val) (frac B.val) z) P = 0 by rwa [heq])
    (show Andre.j z ∉ K from fun h => hn (Or.inr (Or.inl (hu' 0 ▸ h))))
  obtain ⟨i,j,hij,n,hn,hp,h⟩ := hh A B A.property B.property (by rintro _ ⟨w,hw,rfl⟩; exact hval w hw)
  exact Or.inr ⟨i,j,hij,n,Or.inl hn,hp,h _ ⟨z,hz,heq⟩⟩

end
end ZilberPink.Legendre.TriangleCusp
