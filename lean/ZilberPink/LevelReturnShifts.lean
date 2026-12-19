import ZilberPink.LevelReturnKernel
import ZilberPink.LevelReturnDeck

/-!
# Sheet permutations indexed by the finite monodromy image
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

def sectionPt (i : A.cover.Labels f) (t : Metric.ball x₀ r) : A.L.N.Ω :=
  A.L.A.joint.affineEquiv.symm (i.val t)

theorem pos_section (i : A.cover.Labels f) (t) : A.L.A.joint.pos (A.sectionPt f i t) = (i.val t).val :=
  congrArg Subtype.val (A.L.A.joint.affineEquiv.apply_symm_apply (i.val t))

theorem proj_section (i : A.cover.Labels f) (t) :
    G.planeModel.F.pos (A.L.A.map (A.sectionPt f i t)) = (f t).val := by
  rw [A.L.proj_coordinates,A.pos_section,← A.cover.projects]
  exact congrArg Subtype.val (congrFun i.property t)

def shift (i : A.cover.Labels f) (g : ρ.range) : A.cover.Labels f := by
  let q := A.L.A.joint.affineEquiv
  let p := (A.L.deck A.realizes g)
  let B : C(Metric.ball x₀ r,A.cover.total) :=
    ⟨q ∘ p.map ∘ q.symm ∘ i.val,q.continuous.comp (p.continuous.comp (q.symm.continuous.comp i.val.continuous))⟩
  refine ⟨B,funext fun t => Subtype.ext ?_⟩
  change (A.cover.p (B t)).val = _
  rw [A.cover.projects]
  change A.L.A.joint.pos ((A.L.deck A.realizes g).map (A.sectionPt f i t)) ∘ A.L.coordinates = _
  rw [← A.L.proj_coordinates,A.L.deck_proj,A.proj_section]

theorem shift_apply (i : A.cover.Labels f) (g : ρ.range) (t : Metric.ball x₀ r) :
    ((A.shift f i g).val t).val = A.L.A.joint.pos ((A.L.deck A.realizes g).map (A.sectionPt f i t)) := rfl

theorem shift_bijective (i : A.cover.Labels f) (t : Metric.ball x₀ r) : Bijective (A.shift f i) := by
  constructor
  · intro g k e
    have h := congrArg (fun a : A.cover.Labels f => (a.val t).val) e
    change ((A.shift f i g).val t).val = ((A.shift f i k).val t).val at h
    rw [A.shift_apply,A.shift_apply] at h
    exact A.L.deck_injective A.realizes _ (A.L.A.joint.pos_inj h)
  intro k
  have he : A.L.A.map (A.sectionPt f k t) = A.L.A.map (A.sectionPt f i t) :=
    G.planeModel.F.pos_inj ((A.proj_section f k t).trans (A.proj_section f i t).symm)
  obtain ⟨g,hg⟩ := (A.L.deckFiber A.realizes (A.sectionPt f i t)).surjective ⟨_,he⟩
  have h : (A.L.deck A.realizes g).map (A.sectionPt f i t) = A.sectionPt f k t := congrArg Subtype.val hg
  refine ⟨g,(A.cover.bijective f t).1 (Subtype.ext (Subtype.ext ?_))⟩
  change ((A.shift f i g).val t).val = (k.val t).val
  rw [A.shift_apply,h,A.pos_section]

theorem shift_one (i : A.cover.Labels f) : A.shift f i 1 = i := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  exact Subtype.ext ((A.shift_apply f i 1 t).trans ((congrArg _ (A.L.deck_one A.realizes _)).trans (A.pos_section f i t)))

theorem shift_mul (i : A.cover.Labels f) (g k : ρ.range) : A.shift f (A.shift f i g) k = A.shift f i (g*k) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  have he := A.L.A.joint.pos_inj ((A.pos_section f (A.shift f i g) t).trans (A.shift_apply f i g t))
  apply Subtype.ext
  rw [A.shift_apply,A.shift_apply,he]
  exact congrArg _ (A.L.deck_mul A.realizes k g _)

end KernelAt
end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
