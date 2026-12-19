import ZilberPink.MixedCuspMorphism
import ZilberPink.MixedCuspOpposed
import ZilberPink.ComparableEndsGrading

/-! # The real limiting mixed Hodge structure and its logarithms -/

namespace ZilberPink.Coordinates

open Matrix WeightEstimate Set

variable {r k : ℕ} {w : ℤ} {a : Fin r → ℤ} {M B : Mat r} {D : Chains M} {N : Fin k → Mat r}

theorem stepSpace_anti (a : Fin r → ℤ) (B : Mat r) : Antitone (stepSpace a B) := by
  rintro i j hi v ⟨u,hu,he⟩
  exact ⟨u,fun l hl => hu l (fun h => hl (hi.trans h)),he⟩

namespace WeightEstimate.Chains.LimitFiltration

variable (h : D.LimitFiltration w a B)

/-- Index the conjugate Hodge filtration relative to the central weight. -/
noncomputable def mixed : MixedFiltrations ℂ (Vec r) where
  W := D.level
  F := stepSpace a B
  G := fun q => bar (stepSpace a B (w+q))
  inc := D.level_mono
  decF := stepSpace_anti a B
  decG := fun _ _ he _ hv => stepSpace_anti a B (add_le_add_right he w) hv
  low := by obtain ⟨_,he⟩ := D.exists_bottom;exact ⟨_,he⟩
  high := by
    obtain ⟨b,hb⟩ := (finite_range D.grade).bddAbove
    exact ⟨b,top_unique fun x _ => (D.mem_level _ _).mpr fun i hi => (hi.not_ge (hb (mem_range_self i))).elim⟩
  first := by
    obtain ⟨b,hb⟩ := (finite_range a).bddBelow
    refine ⟨b,top_unique fun x _ => (mem_step_iff a B (isUnit_iff_ne_zero.mpr h.det) _ _).mpr ?_⟩
    exact fun i hi => (hi (hb (mem_range_self i))).elim
  last := by
    obtain ⟨b,hb⟩ := (finite_range a).bddAbove
    refine ⟨b+1,bot_unique ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    have he : u = 0 := funext fun i => hu i (not_le.mpr ((hb (mem_range_self i)).trans_lt (lt_add_one b)))
    rw [he,mulVec_zero]
    exact Submodule.zero_mem _
  covers := by
    intro j p
    rw [show w+(j-p+1) = w+j+1-p by omega]
    exact h.covers_level j p
  opposed := by
    intro j p
    rw [show w+(j-p+1) = w+j+1-p by omega]
    exact h.opposed_level j p

theorem morphism {A : Mat r} (hr : A.map (starRingEnd ℂ) = A)
    (hl : ∀ j, MapsTo A.mulVec (D.level j) (D.level (j-2))) (ht : ∀ p, MapsTo A.mulVec (step a B p) (step a B (p-1))) :
    h.mixed.Morphism h.mixed A.mulVecLin (-2) (-1) := by
  refine ⟨hl,ht,?_⟩
  intro q v hv
  change star (A.mulVec v) ∈ step a B (w+(q+ -2- -1))
  rw [star_action hr,show w+(q+ -2- -1) = (w+q)-1 by omega]
  exact ht (w+q) hv

end WeightEstimate.Chains.LimitFiltration

theorem JointCusp.Grading.morphism (h : JointCusp.Grading D w a B N) (i : Fin k) :
    h.lim.mixed.Morphism h.lim.mixed (N i).mulVecLin (-2) (-1) :=
  h.lim.morphism (h.logs.rational i (starRingAut (R := ℂ))) (h.lowers i) (h.trans i)

end ZilberPink.Coordinates
