import ZilberPink.LevelReturnMarked

/-!
# Recovering constants after a number field enlargement
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Function Module Filter RiemannCover Trace GaloisPacket
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
open Separation
namespace KernelAt
variable {hG hx} {H : Type} [Group H] {ρ : M.LoopCompletion x →* H} (A : hG.KernelAt hx ρ)

theorem mem_of_fixed {K : CoeffField} [NumberField K] (hK : A.field ≤ K)
    {v : ℂ} (h : ∀ (σ : ℂ ≃+* ℂ), (∀ y ∈ K, σ y = y) → σ v = v) : v ∈ K := by
  let T : SubfieldQ := K.comap (algebraicClosure ℚ ℂ).val
  have hE : A.E ≤ T := fun w hw => hK ⟨w,hw,rfl⟩
  have hT : T.fixingSubgroup ≤ RiemannCover.galoisGroup (G.planePoint x) := by
    intro g hg
    apply A.constants_plane
    rw [T.mem_fixingSubgroup_iff] at hg
    rw [A.E.mem_fixingSubgroup_iff]
    exact fun w hw => hg _ (hE hw)
  suffices InField T v by
    obtain ⟨t,ht,rfl⟩ := this
    exact ht
  apply inField_of_fixed (G.planePoint x) T hG.punctures (hG.planePoint_algebraic hx) hT
  rintro σ ⟨_,g,hg,hσ⟩
  apply h σ
  intro y hy
  have ha : IsAlgebraic ℚ y := (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) (⟨y,hy⟩ : K)).algHom K.val
  let w : Kbar := ⟨y,mem_algebraicClosure_iff.mpr ha⟩
  rw [T.mem_fixingSubgroup_iff] at hg
  exact (hσ w).trans (congrArg Subtype.val (hg w hy))

end KernelAt
end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
