import ZilberPink.SpinDimensionDefs
import ZilberPink.TRFrozen
import ZilberPink.TRProjection

/-! The sum of the rational block inclusions recovers the original point structure. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Coordinates Matrix Module Function Set WeightedVariation HodgeSum
noncomputable section

variable {ι : Type} [Fintype ι] {r : ℕ} {a : Fin r → ℤ} {Q : Square r ℚ} {B : Mat r}
  {F : ι → Frame} {P : ι → MTQuotient r 3}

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

private structure Part (a : Fin r → ℤ) (B : Mat r) (U : WeightedVariation base.M 0) (T : Mat r) where
  q : Matrix (Fin r) (Fin U.r) ℂ
  s : Matrix (Fin U.r) (Fin r) ℂ
  prod : q * s = T
  ratQ : ∀ σ : ℂ ≃+* ℂ, q.map σ = q
  ratS : ∀ σ : ℂ ≃+* ℂ, s.map σ = s
  maps : ∀ x y, y ∈ U.V.patch x → WeightZeroMap q U.V.label (U.V.H x y) a B

private def Part.plus {U V : WeightedVariation base.M 0} {T S : Mat r}
    (A : Part a B U T) (D : Part a B V S) : Part a B (U.plus V) (T + S) where
  q := A.q * (projLeft U.r V.r).q + D.q * (projRight U.r V.r).q
  s := (projLeft U.r V.r).sectionMap * A.s + (projRight U.r V.r).sectionMap * D.s
  prod := by
    change (A.q * (projLeft U.r V.r).q + D.q * (projRight U.r V.r).q) *
      ((projLeft U.r V.r).sectionMap * A.s + (projRight U.r V.r).sectionMap * D.s) = T + S
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]
    simp only [←Matrix.mul_assoc (projLeft U.r V.r).q,←Matrix.mul_assoc (projRight U.r V.r).q,
      cross_left,cross_right,MTQuotient.right_inv,Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,
      zero_add,add_zero,A.prod,D.prod]
  ratQ σ := by
    change (A.q * (projLeft U.r V.r).q + D.q * (projRight U.r V.r).q).map σ = (A.q * (projLeft U.r V.r).q + D.q * (projRight U.r V.r).q)
    rw [Matrix.map_add _ σ.map_add,Matrix.map_mul,Matrix.map_mul,A.ratQ,D.ratQ,
      MTQuotient.rational_q,MTQuotient.rational_q]
  ratS σ := by
    change ((projLeft U.r V.r).sectionMap * A.s + (projRight U.r V.r).sectionMap * D.s).map σ =
      ((projLeft U.r V.r).sectionMap * A.s + (projRight U.r V.r).sectionMap * D.s)
    rw [Matrix.map_add _ σ.map_add,Matrix.map_mul,Matrix.map_mul,A.ratS,D.ratS,
      MTQuotient.rational_section,MTQuotient.rational_section]
  maps x y hy z hz := by
    rw [show torusOperator 0 (U.plus V).V.label ((U.plus V).V.H x y) z =
      block (torusOperator 0 U.V.label (U.V.H x y) z) (torusOperator 0 V.V.label (V.V.H x y) z)
      from torus_block _ _ _ (U.V.polarized x y hy.1).basis (V.V.polarized x y hy.2).basis z]
    change (A.q * (projLeft U.r V.r).q + D.q * (projRight U.r V.r).q) *
      block (torusOperator 0 U.V.label (U.V.H x y) z) (torusOperator 0 V.V.label (V.V.H x y) z) =
      torusOperator 0 a B z * (A.q * (projLeft U.r V.r).q + D.q * (projRight U.r V.r).q)
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc,Matrix.mul_assoc,project_left,project_right,
      ←Matrix.mul_assoc A.q,←Matrix.mul_assoc D.q,A.maps x y hy.1 z hz,D.maps x y hy.2 z hz,
      Matrix.mul_assoc,Matrix.mul_assoc]

private theorem Splits.part (h : Splits F P a B) [DecidableEq ι] (L : List ι) (hn : L.Nodup) :
    Nonempty (Part a B (joint F L) (∑ i ∈ L.toFinset, (P i).sectionMap * (P i).q)) := by
  induction L with
  | nil =>
    simp only [List.toFinset_nil,Finset.sum_empty]
    exact ⟨⟨0,0,Matrix.mul_zero _,fun _ => by simp,fun _ => by simp,fun _ _ _ _ _ => by
      rw [Matrix.zero_mul,Matrix.mul_zero]⟩⟩
  | cons i L ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨A⟩ := ih hn
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hi)]
    let D : Part a B (F i).system ((P i).sectionMap * (P i).q) :=
      ⟨(P i).sectionMap,(P i).q,rfl,(P i).rational_section,(P i).rational_q,fun _ _ _ => h.lift i⟩
    exact ⟨D.plus A⟩

theorem Splits.quotient (h : Splits F P a B) (hB : Polarized 0 a Q B) :
    (joint F Finset.univ.toList).V.LocalHodgeQuotient (system hB).V := by
  classical
  let U := joint F Finset.univ.toList
  have he : Nonempty (Part a B U 1) := by
    have hk := h.part Finset.univ.toList (Finset.nodup_toList _)
    simpa only [Finset.toList_toFinset,h.total] using hk
  obtain ⟨D⟩ := he
  let T : MTQuotient U.r r := ⟨D.q,D.s,D.prod,D.ratQ,D.ratS⟩
  refine ⟨U.weight,fun x => ⟨x,x,T,(U.V.openPatch _ _ (U.V.covers x)).mono ?_⟩⟩
  intro y hy
  refine ⟨hy,mem_univ _,?_⟩
  change T.Compatible U.V.weight U.V.label (U.V.H x y) a B
  rw [U.weight]
  exact D.maps x y hy

theorem Splits.representation (h : Splits F P a B) (hB : Polarized 0 a Q B) (L : List ι) :
    (system hB).V.LocalHodgeRepresentation (joint F L).V := by
  apply representation_sum
  intro U hU
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hU
  apply Variation.LocalHodgeQuotient.representation
  exact ⟨rfl,fun x => ⟨x,x,P i,base.M.near_of_forall x fun _ => ⟨mem_univ _,mem_univ _,h.proj i⟩⟩⟩

theorem Splits.rank_eq (h : Splits F P a B) (hB : Polarized 0 a Q B) :
    Joint.rank hB = size F Finset.univ.toList := by
  have hk := (h.quotient hB).orbit_le (point Joint.mark)
  have hl := (h.representation hB Finset.univ.toList).orbit_le (point Joint.mark)
  rw [Variation.domain_point,Variation.domain_point] at hk hl
  exact le_antisymm hk hl

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
