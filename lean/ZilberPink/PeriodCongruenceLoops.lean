import ZilberPink.PeriodCongruenceFree
import ZilberPink.ProperSingularCover

/-!
# A single level-three condition suffices for a torsion-free pullback
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

open PrincipalLevel

variable (V : Variation M r) (z : X)

def Variation.thirdKernel : Subgroup (M.Loops z) := integralKernel (V.integerPiMatrices z) 3

theorem Variation.thirdKernel_normal : (V.thirdKernel z).Normal := by
  unfold thirdKernel integralKernel
  infer_instance

theorem Variation.thirdKernel_index :
    0 < (V.thirdKernel z).index ∧ (V.thirdKernel z).index ≤ 3^(r*r) :=
  index_integralKernel _ 3

theorem Variation.free_of_thirdKernel {f : T → X} (hf : N.RegularInCharts M f) (w : T)
    (h : (hf.loops w).range ≤ V.thirdKernel (f w)) :
    ∀ e ∈ (V.pullback hf).monodromyGroup w, IsOfFinOrder e → e = 1 := by
  rintro _ ⟨γ,rfl⟩ he
  let a := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  have h₁ := (mem_integralKernel (V.integerPiMatrices (f w)) 3 (hf.loops w a)).mp (h ⟨a,rfl⟩)
  have h₂ : AtLevel 3 ((V.pullback hf).integerPiMatrices w a) := by
    rw [V.integerPiMatrices_pullback hf w]
    exact h₁
  have h₃ : ((V.pullback hf).transportChange γ).Principal 3 :=
    ⟨_, (V.pullback hf).integerPiMatrices_cast w a,h₂⟩
  exact h₃.eq_one (.inl rfl) he

theorem Variation.freePullback_of_thirdKernel (B : ModelObj) {f : B.X → X}
    (hf : B.M.RegularInCharts M f) (hs : Surjective f) (w : B.X)
    (h : (hf.loops w).range ≤ V.thirdKernel (f w)) : V.FreePullback :=
  ⟨B,f,hf,hs,(V.pullback hf).free_of_free_at (V.free_of_thirdKernel hf w h)⟩

end
end ZilberPink.Coordinates
