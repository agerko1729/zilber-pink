import ZilberPink.ZFBlock
import ZilberPink.ASSquare

/-!
# Independent algebraic monodromy on a product

The second factor occupies the first block, as in the recursively
ordered slot lists. Each loop can be lifted with the other factor
held fixed.
-/

namespace ZilberPink.Coordinates

open Set

namespace HodgeSum

open MatrixWords

variable {r s : ℕ} {H : Set (Mat (r + s))}

theorem regular_block_one (i j : Fin (r + s)) :
    FrameRegular (fun A : Mat r => block A (1 : Mat s) i j) := by
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · simp only [block_ll]; exact FrameRegular.entry _ _
  · simp only [block_lr]; exact FrameRegular.const _
  · simp only [block_rl]; exact FrameRegular.const _
  · simp only [block_rr]; exact FrameRegular.const _

theorem block_one_closure (hH : RationalGroup H) (Γ : Subgroup (RationalChange r))
    (h : ∀ e ∈ Γ, block e.l (1 : Mat s) ∈ H) : MapsTo (fun A => block A (1 : Mat s)) (matrixClosure Γ) H := by
  apply hH.mapsTo_frameClosure regular_block_one
  · rintro _ ⟨e, _, rfl⟩
    exact e.det_left_ne_zero
  · intro A ha
    rw [block_det, Matrix.det_one, mul_one]
    exact ha.1
  rintro _ ⟨e, he, rfl⟩
  exact h _ he

end HodgeSum

namespace Variation

open HodgeSum

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m r s : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y m} (V : Variation M r) (W : Variation N s)
    (hw : W.weight = V.weight)

/-- Pull back each summand from its own factor. -/
noncomputable def productSum : Variation (M.segre N) (s + r) :=
  (W.pullback (M.regular_snd N)).directSum (V.pullback (M.regular_fst N)) hw

theorem productSum_transport {x y : M.Product N} (γ : Path ((M.segre N).point x) ((M.segre N).point y)) :
    ((V.productSum W hw).transportChange γ).l =
      block (W.transportChange ((M.regular_snd N).onPath γ)).l (V.transportChange ((M.regular_fst N).onPath γ)).l := by
  rw [productSum, directSum_transport, pullback_transportChange, pullback_transportChange]

theorem productSum_algebraicMonodromy (u : M.Product N) {A : Mat r} {B : Mat s}
    (ha : A ∈ V.algebraicMonodromy u.fst) (hb : B ∈ W.algebraicMonodromy u.snd) :
    block B A ∈ (V.productSum W hw).algebraicMonodromy u := by
  let J := V.productSum W hw
  have hJ := J.rational_algebraicMonodromy u
  have hl : block B (1 : Mat r) ∈ J.algebraicMonodromy u := by
    refine block_one_closure hJ (W.monodromyGroup u.snd) ?_ hb
    rintro _ ⟨γ, rfl⟩
    let δ := (M.regular_mk_left N u.fst).onPath γ
    have hs : (M.regular_snd N).onPath δ = γ := by apply Path.ext; rfl
    have hf : (M.regular_fst N).onPath δ = Path.refl (M.point u.fst) := by apply Path.ext; rfl
    have h := mem_matrixClosure (J.monodromyGroup u) (show J.transportChange δ ∈ J.monodromyGroup u from ⟨δ,rfl⟩)
    rwa [show (J.transportChange δ).l = _ from V.productSum_transport W hw δ, hs, hf, V.transportChange_refl_l] at h
  have hr : block (1 : Mat s) A ∈ J.algebraicMonodromy u := by
    refine one_block_closure hJ (V.monodromyGroup u.fst) ?_ ha
    rintro _ ⟨γ, rfl⟩
    let δ := (M.regular_mk_right N u.snd).onPath γ
    have hs : (M.regular_snd N).onPath δ = Path.refl (N.point u.snd) := by apply Path.ext; rfl
    have hf : (M.regular_fst N).onPath δ = γ := by apply Path.ext; rfl
    have h := mem_matrixClosure (J.monodromyGroup u) (show J.transportChange δ ∈ J.monodromyGroup u from ⟨δ,rfl⟩)
    rwa [show (J.transportChange δ).l = _ from V.productSum_transport W hw δ, hs, hf, W.transportChange_refl_l] at h
  have he := hJ.mul_mem _ hl _ hr
  rwa [block_mul, mul_one, one_mul] at he

end Variation
end ZilberPink.Coordinates
