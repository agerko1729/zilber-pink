import ZilberPink.JointDominanceCover
import ZilberPink.JointDominanceLie
import ZilberPink.ABZPowers

/-!
# Detecting monodromy Lie directions by separate targets

A different stable target may be used for each nonzero direction
in the monodromy Lie algebra. Intersecting the kernel Lie ideals
reduces to at most the dimension of this Lie algebra many factors.
-/

namespace ZilberPink.Coordinates

open Function Set ProjectiveModel Module
noncomputable section

namespace ModelObj

inductive DominantTuple (A : ModelObj) : ℕ → (B : ModelObj) → (A.X → B.X) → Prop
  | nil (b : origin.X) : DominantTuple A 0 origin (fun _ => b)
  | append {B C : ModelObj} {k : ℕ} {f : A.X → B.X} {g : A.X → C.X}
      (h : DominantTuple A k B f) (hg : A.M.RegularInCharts C.M g) (hc : C.M.StableOverAlgebraics)
      (hd : DenseRange g) : DominantTuple A (k+1) (B.product C) (fun x => Product.mk (f x) (g x))

variable {A B : ModelObj} {k : ℕ} {f : A.X → B.X} (h : A.DominantTuple k B f)
include h

theorem DominantTuple.stable : B.M.StableOverAlgebraics := by
  induction h with
  | nil _ => exact origin_stable
  | @append B C _ _ _ _ _ hc _ ih => exact B.M.stableOverAlgebraics_segre C.M ih hc

theorem DominantTuple.factors : A.FactorwiseDominant B f := by
  induction h with
  | nil b =>
    apply FactorwiseDominant.factor (A.M.regular_const origin.M b)
    exact (show Surjective (fun _ : A.X => b) from fun y => ⟨Classical.arbitrary _,Subsingleton.elim _ y⟩).denseRange
  | append _ hg _ hd ih => exact ih.pair (.factor hg hd)

theorem DominantTuple.regular : A.M.RegularInCharts B.M f := h.factors.regular

end ModelObj

namespace Variation

variable {A B C : ModelObj} {r : ℕ} (V : Variation A.M r) (z : A.X)
    {f : A.X → B.X} {g : A.X → C.X}

def kernelLie (hf : A.M.RegularInCharts B.M f) : Submodule ℂ (Mat r) := V.subgroupLie z (hf.loops z).ker

theorem kernelLie_pair (hf : A.M.RegularInCharts B.M f) (hg : A.M.RegularInCharts C.M g) :
    V.kernelLie z (B := B.product C) (hf.segreMk hg) = V.kernelLie z hf ⊓ V.kernelLie z hg := by
  exact (congrArg (V.subgroupLie z) (hf.ker_segreMk hg z)).trans (V.subgroupLie_inf z _ _)

theorem finiteKernelImage_iff_kernelLie (hf : A.M.RegularInCharts B.M f) :
    V.FiniteKernelImage hf z ↔ V.kernelLie z hf = ⊥ := V.finiteOn_iff_subgroupLie z _

def DetectedByTargets : Prop :=
  ∀ X ∈ lie (V.algebraicMonodromy z), X ≠ 0 →
    ∃ (B : ModelObj) (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f),
      B.M.StableOverAlgebraics ∧ DenseRange f ∧ X ∉ V.kernelLie z hf

private theorem extend_tuple (hv : V.DetectedByTargets z) (n : ℕ) {k : ℕ} (h : A.DominantTuple k B f)
    (hn : finrank ℂ (V.kernelLie z h.regular) ≤ n) :
    ∃ l ≤ k + n, ∃ (C : ModelObj) (g : A.X → C.X) (t : A.DominantTuple l C g), V.FiniteKernelImage t.regular z := by
  induction n using Nat.strong_induction_on generalizing k B f with
  | h n ih =>
    let L := V.kernelLie z h.regular
    by_cases he : L = ⊥
    · exact ⟨k,Nat.le_add_right _ _,B,f,h,(V.finiteKernelImage_iff_kernelLie z h.regular).mpr he⟩
    have ht : ∃ X ∈ L, X ≠ 0 := by
      by_contra! hh
      exact he (bot_unique hh)
    obtain ⟨X,hX,hx⟩ := ht
    obtain ⟨C,g,hg,hc,hd,hy⟩ := hv X (V.subgroupLie_le z _ hX) hx
    let t := h.append hg hc hd
    let U := V.kernelLie z t.regular
    have hu : U = L ⊓ V.kernelLie z hg := V.kernelLie_pair z h.regular hg
    have hh : U < L := by
      rw [hu]
      exact lt_of_le_of_ne inf_le_left (fun e => hy (e.ge hX).2)
    have hl : finrank ℂ U < n := lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hh) hn
    obtain ⟨l,hr,D,u,P,hP⟩ := ih _ hl t le_rfl
    exact ⟨l,by omega,D,u,P,hP⟩

theorem detectedByTargets_iff_tuple :
    V.DetectedByTargets z ↔ ∃ k ≤ V.monodromyDimension z, ∃ (B : ModelObj) (f : A.X → B.X)
      (t : A.DominantTuple k B f), V.FiniteKernelImage t.regular z := by
  constructor
  · intro h
    let t := ModelObj.DominantTuple.nil (A := A) (Classical.arbitrary ModelObj.origin.X)
    have hk : finrank ℂ (V.kernelLie z t.regular) ≤ V.monodromyDimension z :=
      Submodule.finrank_mono (V.subgroupLie_le z _)
    simpa only [zero_add] using V.extend_tuple z h _ t hk
  rintro ⟨k,_,B,f,t,h⟩ X hX hx
  by_contra! hn
  have hm : ∀ {k} {B : ModelObj} {f : A.X → B.X} (t : A.DominantTuple k B f), X ∈ V.kernelLie z t.regular := by
    intro l C g u
    induction u with
    | nil b =>
      exact hn _ _ _ ModelObj.origin_stable
        (show Surjective (fun _ : A.X => b) from fun y => ⟨z,Subsingleton.elim _ y⟩).denseRange
    | append u hg hc hd ih =>
      have he := V.kernelLie_pair z u.regular hg
      exact he.ge ⟨ih,hn _ _ _ hc hd⟩
  exact hx (((V.finiteKernelImage_iff_kernelLie z _).mp h).le (hm t))

variable {V z}

theorem DetectedByTargets.realization (h : V.DetectedByTargets z) : Nonempty (V.MovingLoopRealization A.smooth) := by
  obtain ⟨_,_,_,_,t,ht⟩ := (V.detectedByTargets_iff_tuple z).mp h
  have hl : t.regular.HasHodgeLifts := t.factors.hodgeLifts
  obtain ⟨R,_⟩ := hl.exists_realization t.stable ht
  exact ⟨R⟩

theorem DetectedByTargets.realization_of_cover {f : C.X → A.X} {hf : C.M.RegularInCharts A.M f}
    {x : C.X} (h : (V.pullback hf).DetectedByTargets x)
    (hc : IsCoveringMap hf.onPoints) (ho : Surjective f) (hh : ∀ x, (f ⁻¹' {x}).Finite) :
    Nonempty (V.MovingLoopRealization A.smooth) := by
  obtain ⟨_,_,_,_,t,ht⟩ := ((V.pullback hf).detectedByTargets_iff_tuple x).mp h
  obtain ⟨R,_⟩ := ht.exists_realization_cover hc ho hh t.stable t.factors.hodgeLifts
  exact ⟨R⟩

end Variation
end
end ZilberPink.Coordinates
