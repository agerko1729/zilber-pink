import ZilberPink.GapDirections
import Mathlib.Topology.Instances.Matrix

/-!
# Continuing an element of a matrix kernel at constant rank
-/

namespace ZilberPink.MinorCorrection

open Filter
open scoped Topology

variable {T I J : Type} [TopologicalSpace T] [Fintype I] [Fintype J]

omit [Fintype J] in
private theorem continuous_embed {k : ℕ} (c : Fin k → J) : Continuous (embed (K := ℂ) c) := by
  classical
  apply continuous_pi
  intro j
  simp only [embed,Finset.sum_apply,Pi.single_apply]
  apply continuous_finsetSum
  intro i _
  split_ifs
  · exact continuous_apply _
  exact continuous_const

theorem exists_continuous_kernel {A : T → Matrix I J ℂ} {x : T} {S : Set T}
    (ha : Continuous A) (hr : ∀ᶠ y in 𝓝 x, y ∈ S → (A y).rank = (A x).rank)
    {v : J → ℂ} (hv : (A x).mulVec v = 0) :
    ∃ w : T → J → ℂ, ContinuousAt w x ∧ w x = v ∧
      ∀ᶠ y in 𝓝 x, y ∈ S → (A y).mulVec (w y) = 0 := by
  classical
  obtain ⟨a,b,hd⟩ := exists_fullRank_minor (A x)
  let B := fun y => (A y).submatrix a b
  have hb : Continuous B := continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (b j)).comp ((continuous_apply (a i)).comp ha)
  have hi : ContinuousAt Inv.inv (B x) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd
  have hc : Continuous (fun y => (A y).mulVec v ∘ a) :=
    continuous_pi fun i => (continuous_apply (a i)).comp (ha.matrix_mulVec continuous_const)
  let D := Fin (A x).rank
  have hm : Continuous (fun u : Matrix D D ℂ × (D → ℂ) => u.1.mulVec u.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have he := hm.continuousAt.comp ((hi.comp hb.continuousAt).prodMk hc.continuousAt)
  refine ⟨fun y => corrected (A y) a b v,continuousAt_const.sub ((continuous_embed b).continuousAt.comp he),?_,?_⟩
  · simp [corrected,correction,hv,embed]
  filter_upwards [hr,hb.matrix_det.continuousAt.eventually_ne hd] with y hy hd hy'
  exact mulVec_corrected _ _ _ (hy hy') hd v

end ZilberPink.MinorCorrection
