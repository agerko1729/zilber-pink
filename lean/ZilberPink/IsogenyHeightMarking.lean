import ZilberPink.CMHeightTuple

/-!
# Independent integral changes of marking on an elliptic sum

An abstract collection of elliptic quotients need not control
integral coordinates. Here every entry of the re-marked Lie
algebra comes from one of the re-marked elliptic factors or
vanishes. Direct sums retain this property.
-/

namespace ZilberPink.Legendre.Factors.Decomposition

open Coordinates Coupled UpperCharts
noncomputable section

variable {r : ℕ} {I : Type} {a : Fin r → ℤ} {H : Mat r} {u : I → ℂ} (P : Decomposition a H u)
open HodgeSum MatrixGroups CM

def IntegralBlocks (Q : Matrix (Fin r) (Fin r) ℚ) : Prop :=
  ∀ g : I → SL(2,ℤ), ∃ e : RationalChange r, e.integral ∧
    (∀ x y, pairing Q (e.l.mulVec x) (e.l.mulVec y) = pairing Q x y) ∧
    ∀ i j, (∀ T ∈ P.J, e.act T i j = 0) ∨ ∃ k l m,
      ∀ T ∈ P.J, e.act T i j = (modularChange (g k)).act ((P.q k).l T) l m

theorem integralBlocks_empty {a : Fin 0 → ℤ} {H : Mat 0} (P : Decomposition a H u)
    (Q : Matrix (Fin 0) (Fin 0) ℚ) : P.IntegralBlocks Q := by
  intro g
  refine ⟨1,⟨fun i => i.elim0,fun i => i.elim0⟩,?_,fun i => i.elim0⟩
  simp only [RationalChange.one_l,Matrix.one_mulVec,implies_true]

theorem integralBlocks_single [Nonempty I] {z : ℂ} (hz : 0 < z.im) :
    (single (I:=I) hz).IntegralBlocks form := by
  intro g
  let i : I := Classical.choice inferInstance
  refine ⟨modularChange (g i),modularChange_integral _,modularChange_isometry _,fun j k => ?_⟩
  refine Or.inr ⟨i,j,k,fun T _ => ?_⟩
  change _ = (modularChange (g i)).act ((MTQuotient.identity 2).l T) j k
  simp [MTQuotient.identity,MTQuotient.l_apply]

variable {P} {K : Type} {v : K → ℂ} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem IntegralBlocks.reindex (h : P.IntegralBlocks Q) (f : K → I) (hf : Function.Surjective f)
    (he : ∀ i, v i = u (f i)) : (P.reindex f hf he).IntegralBlocks Q := by
  intro g
  obtain ⟨t,ht⟩ := hf.hasRightInverse
  obtain ⟨e,hi,hq,h⟩ := h (g ∘ t)
  refine ⟨e,hi,hq,fun i j => ?_⟩
  rcases h i j with h | ⟨k,l,m,h⟩
  · exact Or.inl h
  refine Or.inr ⟨t k,l,m,fun X hx => ?_⟩
  change _ = (modularChange (g (t k))).act ((P.q (f (t k))).l X) l m
  rw [ht k]
  exact h X hx

variable {s : ℕ} {b : Fin s → ℤ} {B : Mat s} {D : Decomposition b B v} {R : Matrix (Fin s) (Fin s) ℚ}

private theorem l_comp {p : ℕ} (E : MTQuotient s p) (F : MTQuotient r s) (X : Mat r) :
    (E.comp F).l X = E.l (F.l X) := by simp only [MTQuotient.l_apply,MTQuotient.comp,Matrix.mul_assoc]

theorem IntegralBlocks.plus (h : P.IntegralBlocks Q) (h' : D.IntegralBlocks R) :
    (P.plus D).IntegralBlocks (block Q R) := by
  intro g
  obtain ⟨e,he,hq,h⟩ := h (g ∘ Sum.inl)
  obtain ⟨f,hf,hr,h'⟩ := h' (g ∘ Sum.inr)
  refine ⟨e.blockChange f,RationalChange.blockChange_integral he hf,?_,?_⟩
  · intro x y
    change pairing _ ((block e.l f.l).mulVec x) ((block e.l f.l).mulVec y) = _
    rw [pairing_block,pairing_block,left_mulVec,left_mulVec,right_mulVec,right_mulVec,hq,hr]
  let L := projLeft r s
  let R' := projRight r s
  have hl : L.Compatible 1 (Fin.append a b) (block H B) a H := by
    intro z _
    rw [torus_block _ _ _ P.basis D.basis]
    exact project_left _ _
  have hr' : R'.Compatible 1 (Fin.append a b) (block H B) b B := by
    intro z _
    rw [torus_block _ _ _ P.basis D.basis]
    exact project_right _ _
  have hd := (P.plus D).basis
  have hu (T) (ht : T ∈ (P.plus D).J) :
      (e.blockChange f).act T = block (e.act (L.l T)) (f.act (R'.l T)) := by
    change block e.l f.l * T * block e.v f.v = _
    nth_rw 1 [eq_block_of_respects (hl.respects_lie hd ht) (hr'.respects_lie hd ht)]
    rw [block_mul,block_mul]
    rfl
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · rename_i i j
    rcases h i j with h | ⟨k,l,m,h⟩
    · left
      intro T ht
      rw [hu T ht,block_ll,h _ (hl.maps_lie hd P.basis ht)]
    right
    refine ⟨Sum.inl k,l,m,fun T ht => ?_⟩
    rw [hu T ht,block_ll]
    change _ = (modularChange (g (Sum.inl k))).act (((P.q k).comp L).l T) l m
    rw [l_comp]
    exact h _ (hl.maps_lie hd P.basis ht)
  · exact Or.inl fun T ht => by rw [hu T ht,block_lr]
  · exact Or.inl fun T ht => by rw [hu T ht,block_rl]
  · rename_i i j
    rcases h' i j with h | ⟨k,l,m,h⟩
    · left
      intro T ht
      rw [hu T ht,block_rr,h _ (hr'.maps_lie hd D.basis ht)]
    right
    refine ⟨Sum.inr k,l,m,fun T ht => ?_⟩
    rw [hu T ht,block_rr]
    change _ = (modularChange (g (Sum.inr k))).act (((D.q k).comp R').l T) l m
    rw [l_comp]
    exact h _ (hr'.maps_lie hd D.basis ht)

end
end ZilberPink.Legendre.Factors.Decomposition
