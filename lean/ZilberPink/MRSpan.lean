import ZilberPink.MLSpan
import ZilberPink.NFMonodromy

/-!
# Linear relations between two monodromy representations

A linear relation is tested on the same loop in each system.
It need only be rational on the span of the loop matrices,
where rationality is automatic.
-/

namespace ZilberPink.Coordinates

open Set Filter MatrixWords
open scoped Topology Matrix.Norms.Elementwise

variable {r s : ℕ}

theorem lie_subset_submodule {G : Set (Mat r)} {U : Submodule ℂ (Mat r)} (h : G ⊆ U) : lie G ⊆ U := by
  rintro A ⟨f, _, hf, ha⟩
  have hd : HasDerivAt f A 0 := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    rw [← (ha i j).2]
    exact (ha i j).1.differentiableAt.hasDerivAt
  apply U.closed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope
  filter_upwards [hf.filter_mono nhdsWithin_le_nhds] with z hz
  exact U.smul_mem _ (U.sub_mem (h hz) (h hf.self_of_nhds))

theorem RationalChange.map_l_aut (e : RationalChange r) (σ : ℂ ≃+* ℂ) : e.l.map σ = e.l := by
  ext i j
  obtain ⟨q, hq⟩ := e.l_rat i j
  change σ (e.l i j) = e.l i j
  rw [← hq, map_ratCast]

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s) (z : X)

noncomputable def loopSpan : Submodule ℂ (Mat r) := Submodule.span ℂ (RationalChange.l '' V.monodromyGroup z)

theorem algebraicMonodromy_le_loopSpan : V.algebraicMonodromy z ⊆ V.loopSpan z :=
  fun _ h => affine_mem_span h.2

theorem lie_le_loopSpan : lieSpace (V.rational_algebraicMonodromy z) ≤ V.loopSpan z :=
  lie_subset_submodule (V.algebraicMonodromy_le_loopSpan z)

theorem loop_mem_span (γ : Path (M.point z) (M.point z)) : (V.transportChange γ).l ∈ V.loopSpan z :=
  Submodule.subset_span ⟨_, ⟨γ, rfl⟩, rfl⟩

def LoopMap (F : Mat r →ₗ[ℂ] Mat s) : Prop :=
  ∀ γ : Path (M.point z) (M.point z), F (V.transportChange γ).l = (W.transportChange γ).l

namespace LoopMap

variable {V W z} {F : Mat r →ₗ[ℂ] Mat s} (h : V.LoopMap W z F)

include h

theorem onto : (V.loopSpan z).map F = W.loopSpan z := by
  unfold loopSpan
  rw [Submodule.map_span]
  congr 1
  ext T
  constructor
  · rintro ⟨_, ⟨_, ⟨γ, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨γ, rfl⟩, (h γ).symm⟩
  · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨γ, rfl⟩, rfl⟩, h γ⟩

theorem rational (σ : ℂ ≃+* ℂ) {T : Mat r} (ht : T ∈ V.loopSpan z) :
    T.map σ ∈ V.loopSpan z ∧ F (T.map σ) = (F T).map σ := by
  have hm {t : ℕ} (x : ℂ) (A : Mat t) : (x • A).map σ = σ x • A.map σ := by ext; simp
  have ha {t : ℕ} (A B : Mat t) : (A + B).map σ = A.map σ + B.map σ := by ext; simp
  have hz {t : ℕ} : (0 : Mat t).map σ = 0 := by ext; simp
  induction ht using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨_, ⟨γ, rfl⟩, rfl⟩ := hA
    rw [RationalChange.map_l_aut, h γ, RationalChange.map_l_aut]
    exact ⟨V.loop_mem_span z γ, rfl⟩
  | zero => simp only [hz, map_zero, and_true]; exact (V.loopSpan z).zero_mem
  | add A B _ _ hA hB =>
    rw [ha, map_add, map_add, ha, hA.2, hB.2]
    exact ⟨(V.loopSpan z).add_mem hA.1 hB.1, rfl⟩
  | smul x A _ hA =>
    rw [hm, map_smul, map_smul, hm, hA.2]
    exact ⟨(V.loopSpan z).smul_mem _ hA.1, rfl⟩

end LoopMap
end Variation
end ZilberPink.Coordinates
