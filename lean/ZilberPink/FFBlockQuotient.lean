import ZilberPink.HCComposition
import ZilberPink.MTListPullback

/-! # Sums of rational Hodge quotients in local markings -/

namespace ZilberPink.Coordinates

variable {r s t u v p : ℕ}

namespace HodgeSum

def blockMap (A : Matrix (Fin r) (Fin s) ℂ) (B : Matrix (Fin t) (Fin u) ℂ) :
    Matrix (Fin (r + t)) (Fin (s + u)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

theorem blockMap_mul (A : Matrix (Fin r) (Fin s) ℂ) (B : Matrix (Fin t) (Fin u) ℂ)
    (C : Matrix (Fin s) (Fin v) ℂ) (D : Matrix (Fin u) (Fin p) ℂ) :
    blockMap A B * blockMap C D = blockMap (A * C) (B * D) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_add, blockMap, Matrix.reindex_apply]

theorem blockMap_aut (σ : ℂ ≃+* ℂ) (A : Matrix (Fin r) (Fin s) ℂ) (B : Matrix (Fin t) (Fin u) ℂ) :
    (blockMap A B).map σ = blockMap (A.map σ) (B.map σ) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [blockMap, Matrix.reindex_apply]

end HodgeSum

open HodgeSum

namespace MTQuotient

def identity (r : ℕ) : MTQuotient r r where
  q := 1
  sectionMap := 1
  right_inv := mul_one _
  rational_q σ := Matrix.map_one _ (map_zero σ) (map_one σ)
  rational_section σ := Matrix.map_one _ (map_zero σ) (map_one σ)

theorem identity_compatible (w : ℤ) (a : Fin r → ℤ) (A : Mat r) :
    (identity r).Compatible w a A a A := fun _ _ => (one_mul _).trans (mul_one _).symm

@[simp] theorem l_identity (T : Mat r) : (identity r).l T = T := by simp [l_apply, identity]

/-- Direct sum of quotient maps and their chosen rational sections. -/
def plus (P : MTQuotient r s) (Q : MTQuotient t u) : MTQuotient (r + t) (s + u) where
  q := blockMap P.q Q.q
  sectionMap := blockMap P.sectionMap Q.sectionMap
  right_inv := by
    rw [blockMap_mul, P.right_inv, Q.right_inv]
    exact block_one
  rational_q σ := by rw [blockMap_aut, P.rational_q, Q.rational_q]
  rational_section σ := by rw [blockMap_aut, P.rational_section, Q.rational_section]

@[simp] theorem l_plus_block (P : MTQuotient r s) (Q : MTQuotient t u) (A : Mat r) (B : Mat t) :
    (P.plus Q).l (block A B) = block (P.l A) (Q.l B) := by
  change blockMap P.q Q.q * blockMap A B * blockMap P.sectionMap Q.sectionMap = _
  rw [blockMap_mul, blockMap_mul]
  rfl

theorem Compatible.plus {P : MTQuotient r s} {Q : MTQuotient t u}
    {w : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ} {c : Fin t → ℤ} {d : Fin u → ℤ}
    {A : Mat r} {B : Mat s} {C : Mat t} {D : Mat u}
    (h : P.Compatible w a A b B) (k : Q.Compatible w c C d D)
    (ha : A.det ≠ 0) (hb : B.det ≠ 0) (hc : C.det ≠ 0) (hd : D.det ≠ 0) :
    (P.plus Q).Compatible w (Fin.append a c) (block A C) (Fin.append b d) (block B D) := by
  intro z hz
  rw [torus_block _ _ _ ha hc, torus_block _ _ _ hb hd]
  change blockMap P.q Q.q * blockMap _ _ = blockMap _ _ * blockMap P.q Q.q
  rw [blockMap_mul, blockMap_mul, h z hz, k z hz]

end MTQuotient

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {w : ℤ}

namespace Variation

theorem LocalHodgeQuotient.preferred {V : Variation M r} {W : Variation M s}
    (h : V.LocalHodgeQuotient W) (x : X) : ∃ P, M.Near x (V.ChartQuotient W x x P) := by
  obtain ⟨i, j, P, hp⟩ := h.2 x
  have h₁ := near_chartQuotient_transition hp.self.1 (V.covers x)
  have h₂ := near_chartQuotient_transition (W.covers x) hp.self.2.1
  refine ⟨(MTQuotient.ofChange (W.transition (W.covers x) hp.self.2.1)).comp
    (P.comp (MTQuotient.ofChange (V.transition hp.self.1 (V.covers x)))), (h₁.and (hp.and h₂)).mono ?_⟩
  rintro y ⟨ha, hb, hc⟩
  refine ⟨ha.1, hc.2.1, ?_⟩
  have hd := hc.2.2
  rw [← h.1] at hd
  exact hd.comp (hb.2.2.comp ha.2.2)

end Variation

namespace WeightedVariation

variable {U U' W W' : WeightedVariation M w}

theorem chartQuotient_plus {P : MTQuotient U.r U'.r} {Q : MTQuotient W.r W'.r} {i j x : X}
    (h : U.V.ChartQuotient U'.V i j P x) (k : W.V.ChartQuotient W'.V i j Q x) :
    (U.plus W).V.ChartQuotient (U'.plus W').V i j (P.plus Q) x := by
  refine ⟨⟨h.1, k.1⟩, ⟨h.2.1, k.2.1⟩, ?_⟩
  have hk := k.2.2
  rw [W.weight.trans U.weight.symm] at hk
  exact h.2.2.plus hk (U.V.polarized i x h.1).basis (U'.V.polarized j x h.2.1).basis
    (W.V.polarized i x k.1).basis (W'.V.polarized j x k.2.1).basis

theorem quotient_plus (h : U.V.LocalHodgeQuotient U'.V) (k : W.V.LocalHodgeQuotient W'.V) :
    (U.plus W).V.LocalHodgeQuotient (U'.plus W').V := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨P, hp⟩ := h.preferred x
  obtain ⟨Q, hq⟩ := k.preferred x
  exact ⟨x, x, P.plus Q, (hp.and hq).mono fun _ ht => chartQuotient_plus ht.1 ht.2⟩

end WeightedVariation
end ZilberPink.Coordinates
