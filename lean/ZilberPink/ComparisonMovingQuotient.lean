import ZilberPink.MTDirectQuotient
import ZilberPink.HCComposition
import ZilberPink.LocalGroupContainment

/-!
# Pointwise rational quotients give local Hodge quotients

In a small ball choose a largest point group of the joint variation.
The graph of a quotient there is rational and invariant under the
joint group, so its intertwining identity holds throughout the ball.
-/

namespace ZilberPink.Coordinates

open Matrix HodgeSum Set

variable {r s : ℕ}

private theorem cross_left (r s : ℕ) : (projLeft r s).q * (projRight r s).sectionMap = 0 := by
  ext i j
  have hd : Fin.castAdd s i ≠ Fin.natAdd r j := by
    intro h
    have hh := congrArg Fin.val h
    change i.val = r + j.val at hh
    omega
  change (∑ k : Fin (r+s), (if Fin.castAdd s i = k then 1 else 0) *
    (if k = Fin.natAdd r j then 1 else 0)) = (0 : ℂ)
  simpa using hd

private theorem cross_right (r s : ℕ) : (projRight r s).q * (projLeft r s).sectionMap = 0 := by
  ext i j
  have hd : Fin.natAdd r i ≠ Fin.castAdd s j := by
    intro h
    have hh := congrArg Fin.val h
    change r + i.val = j.val at hh
    omega
  change (∑ k : Fin (r+s), (if Fin.natAdd r i = k then 1 else 0) *
    (if k = Fin.castAdd s j then 1 else 0)) = (0 : ℂ)
  simpa using hd

private noncomputable def graphQuotient (e : MTQuotient r s) : MTQuotient (r+s) s where
  q := e.q * (projLeft r s).q + (projRight r s).q
  sectionMap := (projRight r s).sectionMap
  right_inv := by rw [Matrix.add_mul, Matrix.mul_assoc, cross_left, Matrix.mul_zero, zero_add, MTQuotient.right_inv]
  rational_q σ := by
    rw [Matrix.map_add _ σ.map_add, Matrix.map_mul, e.rational_q, MTQuotient.rational_q, MTQuotient.rational_q]
  rational_section := (projRight r s).rational_section

private theorem graph_block (e : MTQuotient r s) (A : Mat r) (B : Mat s) :
    (graphQuotient e).q * block A B = (e.q * A) * (projLeft r s).q + B * (projRight r s).q := by
  change (e.q * (projLeft r s).q + (projRight r s).q) * block A B = _
  rw [Matrix.add_mul, Matrix.mul_assoc, project_left, project_right, ← Matrix.mul_assoc]

theorem MTQuotient.Compatible.intertwines_joint_group {e : MTQuotient r s} {w : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ}
    {A T : Mat r} {B U : Mat s} (he : e.Compatible w a A b B) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (ht : block T U ∈ pointGroup w (Fin.append a b) (block A B)) :
    e.q * T = U * e.q := by
  have hc : (graphQuotient e).Compatible w (Fin.append a b) (block A B) b B := by
    intro t h
    rw [torus_block _ _ _ ha hb, graph_block, he t h, Matrix.mul_assoc, ← Matrix.mul_add]
    rfl
  have hd : (block A B).det ≠ 0 := by rw [block_det]; exact mul_ne_zero ha hb
  have hh := hc.respects_pointGroup hd ht
  rw [MTQuotient.Respects, MTQuotient.l_apply, graph_block] at hh
  change _ = (_ * (projRight r s).sectionMap) * (e.q * (projLeft r s).q + (projRight r s).q) at hh
  simp only [Matrix.add_mul, Matrix.mul_assoc, cross_left, Matrix.mul_zero, zero_add,
    MTQuotient.right_inv, Matrix.mul_one] at hh
  have ht' := congrArg (fun V : Matrix (Fin s) (Fin (r+s)) ℂ => V * (projLeft r s).sectionMap) hh
  simpa only [Matrix.add_mul, Matrix.mul_assoc, cross_right, Matrix.mul_zero, add_zero,
    MTQuotient.right_inv, Matrix.mul_one] using ht'

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s}

theorem LocalHodgeQuotient.of_pointwise (hs : M.Smooth) (hw : V.weight = W.weight)
    (h : ∀ x, ∃ P : MTQuotient r s, P.Compatible V.weight V.label (V.H x x) W.label (W.H x x)) :
    V.LocalHodgeQuotient W := by
  refine ⟨hw,fun x => ?_⟩
  let J := V.directSum W hw
  obtain ⟨A⟩ := hs.2.exists_local_plot x
  obtain ⟨_,_,u,hu,hp,_,hg⟩ := J.exists_generic_local_group A (J.covers x)
  let y := A.g u
  have hi : y ∈ V.patch x ∧ y ∈ W.patch x := (hp u hu).2.1
  obtain ⟨P,hP⟩ := h y
  have h₁ := (V.near_chartQuotient_transition (V.covers y) hi.1).self.2.2
  have h₂ := (W.near_chartQuotient_transition hi.2 (W.covers y)).self.2.2
  rw [← hw] at h₂
  let Q := (MTQuotient.ofChange (W.transition hi.2 (W.covers y))).comp
    (P.comp (MTQuotient.ofChange (V.transition (V.covers y) hi.1)))
  have hQ : Q.Compatible V.weight V.label (V.H x y) W.label (W.H x y) := h₂.comp (hP.comp h₁)
  refine ⟨x,x,Q,hg.mono ?_⟩
  intro z hz
  obtain ⟨hz,hg⟩ := hz (mem_univ _)
  refine ⟨hz.1,hz.2,fun t ht => ?_⟩
  apply hQ.intertwines_joint_group (V.polarized _ _ hi.1).basis (W.polarized _ _ hi.2).basis
  apply hg
  rw [← torus_block _ _ _ (V.polarized _ _ hz.1).basis (W.polarized _ _ hz.2).basis]
  exact torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ (J.polarized _ _ hz).basis ht)

end Variation
end ZilberPink.Coordinates
