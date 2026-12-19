import ZilberPink.LevelReturnShifts
import ZilberPink.LevelReturnTransport

/-!
# One returned point gives all translates over its own field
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
open Precision DiskMoments
variable {J : CoeffField} (hj : A.field ≤ J) (p : Point J (A.L.d+n+1))

theorem returns_fiber (hj : A.field ≤ J) (i : A.cover.Labels f) (t : Metric.ball x₀ r)
    (ht : p.val = (i.val t).val) :
    ∃ y : ρ.range → Fin (A.L.d+n+1) → p.field, y 1 = p.coord ∧
      (∀ g, algebraMap p.field ℂ ∘ y g = ((A.shift f i g).val t).val) ∧
      ∀ (K : CoeffField) (hk : p.field ≤ K) (σ : K →+* ℂ),
        σ.comp (IntermediateField.inclusion (p.level.trans hk)).toRingHom = algebraMap J ℂ →
        ∀ (k : A.cover.Labels f) (s : Metric.ball x₀ r), σ ∘ p.extend hk = (k.val s).val →
          ∀ g, σ ∘ IntermediateField.inclusion hk ∘ y g = ((A.shift f k g).val s).val := by
  let z := A.sectionPt f i t
  let Z := fun g => (A.L.deck A.realizes g).map z
  have hz : p.val = A.L.A.joint.pos z := ht.trans (A.pos_section f i t).symm
  have hmem (g : ρ.range) (j : Fin (A.L.d+n+1)) : A.L.A.joint.pos (Z g) j ∈ p.field := by
    apply A.fiber_inField (hj.trans p.level) z _ _ (A.L.deck_proj A.realizes g z)
    intro l
    rw [← hz]
    exact (p.coord l).property
  let y (g : ρ.range) (j) := (⟨_,hmem g j⟩ : p.field)
  have hy (g : ρ.range) : algebraMap p.field ℂ ∘ y g = ((A.shift f i g).val t).val := rfl
  refine ⟨y,?_,hy,?_⟩
  · have h := hy 1
    rw [A.shift_one,← ht] at h
    exact funext fun j => Subtype.ext (congrFun h j)
  intro K hk σ hσ k s hs g
  have h' : σ.comp (IntermediateField.inclusion (hj.trans (p.level.trans hk))).toRingHom = algebraMap A.field ℂ :=
    RingHom.ext fun a => RingHom.congr_fun hσ (IntermediateField.inclusion hj a)
  rw [A.shift_apply]
  exact A.transport_deck _ σ h' g z (A.sectionPt f k s) (p.extend hk) (IntermediateField.inclusion hk ∘ y g)
    hz (hs.trans (A.pos_section f k s).symm) rfl

end KernelAt
end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
