import ZilberPink.MUFlags
import ZilberPink.ASNhood

/-!
# A rational Hodge identification at a joint generic point

The kernel of the rational projection (u,v) ↦ e u + v
records the identification. Its invariance under the joint
point group propagates the identification along every path.
-/

namespace ZilberPink.Coordinates

open Matrix HodgeSum Set

variable {r : ℕ}

private theorem cross_left (r : ℕ) : (projLeft r r).q * (projRight r r).sectionMap = 0 := by
  ext i j
  have hd : Fin.castAdd r i ≠ Fin.natAdd r j := by
    intro h
    have hh := congrArg Fin.val h
    change i.val = r + j.val at hh
    omega
  change (∑ k : Fin (r+r), (if Fin.castAdd r i = k then 1 else 0) *
    (if k = Fin.natAdd r j then 1 else 0)) = (0 : ℂ)
  simpa using hd

private theorem cross_right (r : ℕ) : (projRight r r).q * (projLeft r r).sectionMap = 0 := by
  ext i j
  have hd : Fin.natAdd r i ≠ Fin.castAdd r j := by
    intro h
    have hh := congrArg Fin.val h
    change r + i.val = j.val at hh
    omega
  change (∑ k : Fin (r+r), (if Fin.natAdd r i = k then 1 else 0) *
    (if k = Fin.castAdd r j then 1 else 0)) = (0 : ℂ)
  simpa using hd

private noncomputable def graphQuotient (e : RationalChange r) : MTQuotient (r+r) r where
  q := e.l * (projLeft r r).q + (projRight r r).q
  sectionMap := (projRight r r).sectionMap
  right_inv := by rw [Matrix.add_mul, Matrix.mul_assoc, cross_left, Matrix.mul_zero, zero_add, MTQuotient.right_inv]
  rational_q σ := by
    rw [Matrix.map_add _ σ.map_add, Matrix.map_mul, e.map_l_aut, MTQuotient.rational_q, MTQuotient.rational_q]
  rational_section := (projRight r r).rational_section

private theorem graph_block (e : RationalChange r) (A B : Mat r) :
    (graphQuotient e).q * block A B = (e.l * A) * (projLeft r r).q + B * (projRight r r).q := by
  change (e.l * (projLeft r r).q + (projRight r r).q) * block A B = _
  rw [Matrix.add_mul, Matrix.mul_assoc, project_left, project_right, ← Matrix.mul_assoc]

theorem RationalChange.intertwines_joint_group (e : RationalChange r) {w : ℤ} {a b : Fin r → ℤ}
    {A B T U : Mat r} (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (he : ∀ t : ℂ, t ≠ 0 → e.l * torusOperator w a A t = torusOperator w b B t * e.l)
    (ht : block T U ∈ pointGroup w (Fin.append a b) (block A B)) :
    e.l * T = U * e.l := by
  have hc : (graphQuotient e).Compatible w (Fin.append a b) (block A B) b B := by
    intro t h
    rw [torus_block _ _ _ ha hb, graph_block, he t h, Matrix.mul_assoc, ← Matrix.mul_add]
    rfl
  have hd : (block A B).det ≠ 0 := by rw [block_det]; exact mul_ne_zero ha hb
  have hh := hc.respects_pointGroup hd ht
  rw [MTQuotient.Respects, MTQuotient.l_apply, graph_block] at hh
  change _ = (_ * (projRight r r).sectionMap) * (e.l * (projLeft r r).q + (projRight r r).q) at hh
  simp only [Matrix.add_mul, Matrix.mul_assoc, cross_left, Matrix.mul_zero, zero_add,
    MTQuotient.right_inv, Matrix.mul_one] at hh
  have ht' := congrArg (fun V : Matrix (Fin r) (Fin (r+r)) ℂ => V * (projLeft r r).sectionMap) hh
  simpa only [Matrix.add_mul, Matrix.mul_assoc, cross_right, Matrix.mul_zero, add_zero,
    MTQuotient.right_inv, Matrix.mul_one] using ht'

private theorem zero_weight_operator (w : ℤ) (a : Fin r → ℤ) {A : Mat r} (ha : A.det ≠ 0)
    {t : ℂ} (ht : t ≠ 0) :
    torusOperator 0 a A t = (star t)^(-w) • torusOperator w a A t := by
  symm
  apply (torusOperator_iff _ _ _ ha t _).mpr
  intro i j
  rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, (torusOperator_iff w a A ha t _).mp rfl,
    show 0 - a j = -w + (w - a j) by omega, zpow_add₀ (star_ne_zero.mpr ht)]
  ring

theorem WeightZeroMap.of_common_weight {w : ℤ} {a b : Fin r → ℤ} {A B T : Mat r}
    (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (h : ∀ t : ℂ, t ≠ 0 → T * torusOperator w a A t = torusOperator w b B t * T) :
    WeightZeroMap T a A b B := by
  intro t ht
  rw [zero_weight_operator w a ha ht, zero_weight_operator w b hb ht, Matrix.mul_smul, Matrix.smul_mul, h t ht]

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V W : Variation M r) (hw : V.weight = W.weight) {z x : X}

theorem intertwines_transport_of_joint_max (hs : M.Smooth)
    (hm : (V.directSum W hw).dimPointLie z = (V.directSum W hw).data.g (whole X))
    (e : RationalChange r)
    (he : ∀ t : ℂ, t ≠ 0 → e.l * torusOperator V.weight V.label (V.H z z) t =
      torusOperator W.weight W.label (W.H z z) t * e.l)
    (γ : Path (M.point x) (M.point z)) {t : ℂ} (ht : t ≠ 0) :
    e.l * torusOperator V.weight V.label (V.transportedFrame γ).val t =
      torusOperator W.weight W.label (W.transportedFrame γ).val t * e.l := by
  have hu := V.joint_transported_torus W hw γ ht
  rw [(V.directSum W hw).genericGroup_eq_of_max hs hm] at hu
  rw [← hw] at he
  exact e.intertwines_joint_group (V.polarized _ _ (V.covers z)).basis
    (W.polarized _ _ (W.covers z)).basis he hu

end Variation
end ZilberPink.Coordinates
