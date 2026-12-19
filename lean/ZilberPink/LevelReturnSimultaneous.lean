import ZilberPink.LevelReturnFiber
import ZilberPink.LevelReturnAll

/-!
# Packets giving every prescribed left translation of the full finite level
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


open Precision DiskMoments Locus Metric
variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {a : ℕ} {v : ℕ → Vec (n+1)} {N : MaximalSystem I u v}
    {j : Fin (dimension N.s) ↪ Fin (n+1)} {R : ℝ}
    (F : N.FineSheet a j R) (hf : MapsTo F.lift (ball (v a ∘ j) R) A.cover.base)
    (i : F.labels A.cover hf) {J : CoeffField} {U : Set (Vec (dimension N.s))} {D B : ℝ}

def translations (U : Set (Vec (dimension N.s))) (p : Point J (A.L.d+n+1))
    (y : ρ.range → Fin (A.L.d+n+1) → p.field) {K : CoeffField} (hk : p.field ≤ K) (w : ρ.range) : Set (K →+* ℂ) :=
  {σ | σ.comp (IntermediateField.inclusion (p.level.trans hk)).toRingHom = algebraMap J ℂ ∧
    ∃ t : ball (v a ∘ j) R, t.val ∈ U ∧ ∀ g, σ ∘ IntermediateField.inclusion hk ∘ y g =
      ((A.shift (F.chart A.cover hf) i (w*g)).val t).val}

def AllTranslations (J : CoeffField) (U : Set (Vec (dimension N.s))) (D B : ℝ) : Prop :=
  ∃ (p : Point J (A.L.d+n+1)) (y : ρ.range → Fin (A.L.d+n+1) → p.field) (t : ball (v a ∘ j) R)
    (d h : ℕ), t.val ∈ U ∧ ArithmeticCost (F.lift t.val) d h ∧ y 1 = p.coord ∧
    (∀ g, algebraMap p.field ℂ ∘ y g = ((A.shift (F.chart A.cover hf) i g).val t).val) ∧
    ∀ (K : CoeffField) [NumberField K] (hk : p.field ≤ K) (w : ρ.range),
      let μ := LineApprox.mass (A.translations F hf i U p y hk w)
      0 < μ ∧ h + D ≤ B * μ

theorem allTranslations (hj : A.field ≤ J)
    (h : F.DiskSaving J (F.sheets A.cover hf) A.L.coordinates U 1 D B i) :
    A.AllTranslations F hf i J U D B := by
  let f := F.chart A.cover hf
  have ht (k : F.labels A.cover hf) (t : ball (v a ∘ j) R) : (k.val t).val ∘ A.L.coordinates ∘ j = t.val := by
    rw [← comp_assoc,F.label_projects hf k t,F.projects _ t.property]
  obtain ⟨p,d,hgt,⟨⟨t,hp⟩,_⟩,hu,hcost,hm⟩ := h
  change (i.val t).val = p.val at hp
  rw [← hp,ht] at hu
  rw [← hp,F.label_projects hf i t] at hcost
  obtain ⟨y,hy,he,hσ⟩ := A.returns_fiber f p hj i t hp.symm
  refine ⟨p,y,t,d,hgt,hu,hcost,hy,he,fun K _ hk w => ?_⟩
  let k : F.labels A.cover hf := A.shift f i w
  let S := {z ∈ F.liftedHits A.L.coordinates (F.sheets A.cover hf) k | z ∘ A.L.coordinates ∘ j ∈ U}
  have hp : DiskMoments.packet (IntermediateField.inclusion (p.level.trans hk)).toRingHom (p.extend hk) S =
      A.translations F hf i U p y hk w := by
    ext σ
    constructor
    · rintro ⟨hk',⟨⟨s,hs⟩,_⟩,hu⟩
      change (k.val s).val = σ ∘ p.extend hk at hs
      rw [← hs,ht] at hu
      refine ⟨hk',s,hu,fun g => ?_⟩
      rw [← A.shift_mul]
      exact hσ K hk σ hk' k s hs.symm g
    rintro ⟨hk',s,hu,hs⟩
    have h₁ := hs 1
    rw [mul_one,hy] at h₁
    change σ ∘ p.extend hk = (k.val s).val at h₁
    refine ⟨hk',?_⟩
    rw [h₁]
    refine ⟨⟨⟨s,rfl⟩,?_⟩,?_⟩
    · rw [ht]
      exact F.label_projects hf k s
    rwa [ht]
  have heq : p.mass hk S = LineApprox.mass (A.translations F hf i U p y hk w) := congrArg LineApprox.mass hp
  rw [← heq]
  simpa only [Nat.cast_one,one_mul] using hm K hk k

end KernelAt
end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
