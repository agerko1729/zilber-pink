import ZilberPink.JointDominanceDetection

/-!
# A tuple minimizing the remaining Lie algebra

Choose a stable target map with Hodge lifts whose kernel
Lie algebra has least dimension. Pairing with any other
such map shows that the chosen kernel ideal is contained
in its kernel ideal.
-/

namespace ZilberPink.Coordinates.Variation

open Set Function ProjectiveModel Module
noncomputable section

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r) (z : A.X)

def UnseenByTargets : Prop :=
  ∀ (B : ModelObj) (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f), B.M.StableOverAlgebraics →
    hf.HasHodgeLifts → V.kernelLie z hf = lieSpace (V.rational_algebraicMonodromy z)

theorem UnseenByTargets.dominant {B : ModelObj} {f : A.X → B.X}
    (h : V.UnseenByTargets z) (hf : A.M.RegularInCharts B.M f) (hb : B.M.StableOverAlgebraics) (hd : DenseRange f) :
    V.kernelLie z hf = lieSpace (V.rational_algebraicMonodromy z) :=
  h B f hf hb (hf.hasHodgeLifts_of_denseRange hd)

theorem exists_minimal_kernelLie :
    ∃ (B : ModelObj) (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f),
      B.M.StableOverAlgebraics ∧ hf.HasHodgeLifts ∧
      ∀ (C : ModelObj) (g : A.X → C.X) (hg : A.M.RegularInCharts C.M g), C.M.StableOverAlgebraics →
        hg.HasHodgeLifts → V.kernelLie z hf ≤ V.kernelLie z hg := by
  let P := fun n : ℕ => ∃ (B : ModelObj) (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f),
    B.M.StableOverAlgebraics ∧ hf.HasHodgeLifts ∧ finrank ℂ (V.kernelLie z hf) = n
  let t := ModelObj.DominantTuple.nil (A := A) (Classical.arbitrary ModelObj.origin.X)
  have hx : ∃ n, P n := ⟨_,_,_,t.regular,t.stable,t.factors.hodgeLifts,rfl⟩
  obtain ⟨m,⟨B,f,hf,hb,hk,he⟩,hm⟩ := exists_minimal_of_wellFoundedLT P hx
  refine ⟨B,f,hf,hb,hk,fun C g hg hc hl => ?_⟩
  let J := V.kernelLie z hf ⊓ V.kernelLie z hg
  have ht : P (finrank ℂ J) :=
    ⟨B.product C,_,hf.segreMk hg,B.M.stableOverAlgebraics_segre C.M hb hc,hk.segreMk hl,
      congrArg (fun L : Submodule ℂ (Mat r) => finrank ℂ L) (V.kernelLie_pair z hf hg)⟩
  have hle : J ≤ V.kernelLie z hf := inf_le_left
  have hb' : m ≤ finrank ℂ J := hm ht ((Submodule.finrank_mono hle).trans_eq he)
  have he' := Submodule.eq_of_le_of_finrank_le hle (he.le.trans hb')
  exact he'.ge.trans inf_le_right

theorem monodromyDimension_zero_of_period_zero (hp : V.data.p (whole A.X) = 0) :
    V.monodromyDimension z = 0 := by
  have hΓ := V.finite_monodromy_of_period_zero A.smooth hp z
  have hf : V.FiniteOn z ⊤ := by
    refine (hΓ.image RationalChange.l).subset ?_
    rintro _ ⟨g,hg,rfl⟩
    refine ⟨V.loopChange z g,?_,V.loopChange_left z g⟩
    rw [← V.loopChange_top]
    exact ⟨g,hg,rfl⟩
  have hz := (V.finiteOn_iff_subgroupLie z ⊤).mp hf
  have he : V.subgroupLie z ⊤ = lieSpace (V.rational_algebraicMonodromy z) :=
    congrArg (fun Γ : Subgroup (RationalChange r) => lieSpace (rational_matrixClosure Γ)) (V.loopChange_top z)
  rw [monodromyDimension,← he,hz,finrank_bot]

end
end ZilberPink.Coordinates.Variation
