import ZilberPink.LevelReturnSimultaneous

/-!
# Quantitative packets on a parameter disk
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Function Module Filter RiemannCover Trace GaloisPacket
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
open LevelReturn Separation SheetReturns
namespace KernelAt
variable {hG hx} {H : Type} [Group H] [Finite H] {ρ : M.LoopCompletion x →* H} (A : hG.KernelAt hx ρ)

local instance : PathConnectedSpace G.planeModel.Ω := M.pathConnected_points

variable {d : ℕ} {x₀ : Vec d} {r : ℝ} (f : C(Metric.ball x₀ r,A.cover.base))
open Precision DiskMoments Locus Metric
variable (i : A.cover.Labels f) {J : CoeffField} {U : Set (Vec d)} {D B : ℝ}

def translationPacket (U : Set (Vec d)) (p : Point J (A.L.d+n+1))
    (y : ρ.range → Fin (A.L.d+n+1) → p.field) {K : CoeffField} (hk : p.field ≤ K) (w : ρ.range) : Set (K →+* ℂ) :=
  {σ | σ.comp (IntermediateField.inclusion (p.level.trans hk)).toRingHom = algebraMap J ℂ ∧
    ∃ t : ball x₀ r, t.val ∈ U ∧ ∀ g, σ ∘ IntermediateField.inclusion hk ∘ y g =
      ((A.shift f i (w*g)).val t).val}

def PacketBound (J : CoeffField) (U : Set (Vec d)) (D B : ℝ) : Prop :=
  ∃ (p : Point J (A.L.d+n+1)) (y : ρ.range → Fin (A.L.d+n+1) → p.field) (t : ball x₀ r)
    (d h : ℕ), t.val ∈ U ∧ ArithmeticCost ((f t).val) d h ∧ y 1 = p.coord ∧
    (∀ g, algebraMap p.field ℂ ∘ y g = ((A.shift f i g).val t).val) ∧
    ∀ (K : CoeffField) [NumberField K] (hk : p.field ≤ K) (w : ρ.range),
      let μ := LineApprox.mass (A.translationPacket f i U p y hk w)
      0 < μ ∧ h + D ≤ B * μ


variable {A f i}

theorem PacketBound.weaken {D' B' : ℝ} (h : A.PacketBound f i J U D B) (h₁ : D' ≤ D) (h₂ : B ≤ B') :
    A.PacketBound f i J U D' B' := by
  obtain ⟨p,y,t,l,b,hu,hc,he,hf,hp⟩ := h
  refine ⟨p,y,t,l,b,hu,hc,he,hf,fun K _ hk w => ?_⟩
  obtain ⟨hm,h⟩ := hp K hk w
  exact ⟨hm,(add_le_add_right h₁ _).trans (h.trans (mul_le_mul_of_nonneg_right h₂ hm.le))⟩

end KernelAt
end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
