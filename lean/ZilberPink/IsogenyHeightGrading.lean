import ZilberPink.IsogenyHeightDirection

/-! # A bounded integral spanning family for the joint grading -/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open MatrixGroups UpperCharts Factors
open scoped Classical

variable {I : Type} {u : I → ℂ} {r : ℕ} {a : Fin r → ℤ} {H : Mat r} {b : ℕ}
    (P : Decomposition a H u) {g : I → SL(2,ℤ)} (W : Submodule ℂ (Mat r))

theorem grade_mem [Finite I] (hb : 1 ≤ b) (hg : Plans P g b) (hw : Represents P W g b) :
    grade 1 a H ∈ W := by
  classical
  let F := {i : I // primary u i = i ∧ ¬QuadraticSlope (u i)}
  letI := Fintype.ofFinite F
  choose X hx hW hq using fun i : F => class_grade P W i.property.2 i.property.1 hb hg hw
  let A := ∑ i, X i
  have ha : A ∈ P.J := P.J.sum_mem fun i _ => hx i
  have hw' : A ∈ W := W.sum_mem fun i _ => hW i
  have hd : grade 1 a H - A ∈ W := by
    apply hw _ (P.J.sub_mem (grade_mem_lie 1 a H P.basis) ha)
    intro j l m
    rw [map_sub]
    by_cases h : QuadraticSlope (u j)
    · have he : (P.q j).l A = 0 := by
        unfold A
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro i _
        have hn : primary u j ≠ i.val := by
          intro hi
          exact P.related_active i.property.2 (hi ▸ primary_related u j) h
        rw [hq,if_neg hn]
      rw [he,sub_zero,(P.compatible j).l_grade]
      exact (hg j).1 h _ _
    let i : F := ⟨primary u j,primary_idem u j,P.related_active h (primary_related u j).symm⟩
    have he : (P.q j).l A = (P.q j).l (grade 1 a H) := by
      unfold A
      rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i),hq,if_pos rfl]
      intro k _ hn
      rw [hq,if_neg (show primary u j ≠ k.val from fun h' => hn (Subtype.ext h'.symm))]
    rw [he,sub_self,RationalChange.act,mul_zero,zero_mul,Matrix.zero_apply]
    exact Entry.zero hb
  simpa only [sub_add_cancel] using W.add_mem hd hw'

theorem marked_generators [Finite I] {Q : Matrix (Fin r) (Fin r) ℚ} (hi : P.IntegralBlocks Q)
    (hB : Polarized 1 a Q H) (hb : 2 ≤ b) (hc : Control u b) :
    ∃ e : RationalChange r, e.integral ∧ (∀ x y, pairing Q (e.l.mulVec x) (e.l.mulVec y) = pairing Q x y) ∧
      ∃ (hp : Polarized 1 a Q (e.l*H)) (D : Type) (T : D → Matrix (Fin r) (Fin r) ℤ),
        Tensor.GradeSpan hp T ∧ ∀ i s t, ‖(T i s t : ℂ)‖ ≤ (b:ℝ)^(4*((r*r+1)*2)) := by
  obtain ⟨g,hg⟩ := exists_plan P hc
  obtain ⟨e,he,hq,hr⟩ := hi g
  have hp := hB.of_rational_isometry hB e hq
  have hm (p) : e.l.mulVec '' piece a H p = piece a (e.l * H) p := (columnSpace_mul ..).symm
  let G := rational_pointGroup 1 a (e.l*H) hp.basis
  let L := lieSpace G
  let c := 4*b^2
  let N := (r*r+1)*2
  let W := (smallSpan L (c^N)).comap (sandwich e.l e.v)
  have hh : 1 ≤ c := by unfold c; nlinarith
  have hw : Represents P W g c := by
    intro T ht hT
    have hL : e.act T ∈ L := e.maps_lie (e.maps_group hm) ht
    apply mem_smallSpan L (fun σ _ h => G.map_mem_lie σ h) hL hh
    intro i j
    rcases hr i j with h | ⟨k,l,m,h⟩
    · rw [h T ht]
      exact Entry.zero hh
    rw [h T ht]
    exact hT _ _ _
  have h : e.act (grade 1 a H) ∈ smallSpan L (c^N) := grade_mem P W hh hg hw
  rw [e.act_grade 1 hB.basis hp.basis hm] at h
  have hd : c^N ≤ b^(4*N) := by
    rw [pow_mul b 4 N,show b^4 = b^2*b^2 by ring]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (show 4 ≤ b^2 by nlinarith)) _
  let S := smallIntegral L (↑(c^N):ℝ)
  refine ⟨e,he,hq,hp,S,Subtype.val,⟨fun i => i.property.1,?_⟩,fun i s t => ?_⟩
  · rw [← Set.image_eq_range (fun A : Matrix (Fin r) (Fin r) ℤ => A.map (Int.castRingHom ℂ)) S]
    exact h
  exact (i.property.2 s t).trans (by exact_mod_cast hd)

end
end ZilberPink.Legendre.IsogenyHeight
