import ZilberPink.BKUReturnSweepFamily
import ZilberPink.BKUReturnSweepTranslate

/-!
# A detector retained inside the prescribed family

As in CMSweepDetector, take the first strict rank increase.
The new system is obtained by prepending only elliptic terms.
-/

namespace ZilberPink.Coordinates.RankOneProducts

open Set WeightedVariation CMSweep AffinePrincipal MovingField
noncomputable section
variable (C : SweepFamily) {A B : ModelObj} {ha : A.M.StableOverAlgebraics}
    {W : WeightedVariation A.M 0} (h : C.accepts ha W) (Y : Subvariety A.X)

include h in
private theorem prepend_detector (L : List (WeightedVariation A.M 0))
    (hp : ∀ E ∈ L, ∀ T, C.accepts ha T → C.accepts ha (E.plus T)) :
    C.accepts ha (sum (L ++ [W])) ∧
    (W.V.data.a Y < (sum (L ++ [W])).V.data.a Y → ∃ E ∈ L, ∃ U, C.accepts ha U ∧ Detects W Y U E) := by
  induction L with
  | nil =>
    rw [List.nil_append,sum_singleton]
    exact ⟨h,fun hn => hn.false.elim⟩
  | cons E L ih =>
    let T := sum (L ++ [W])
    obtain ⟨ht,hd⟩ := ih fun F hF => hp F (List.mem_cons_of_mem _ hF)
    have hc := hp E (List.mem_cons_self ..) T ht
    refine ⟨hc,fun hu => ?_⟩
    by_cases hr : W.V.data.a Y < T.V.data.a Y
    · obtain ⟨F,hF,U,hU,he⟩ := hd hr
      exact ⟨F,List.mem_cons_of_mem _ hF,U,hU,he⟩
    have he : T.V.LocalHodgeQuotient W.V := quotient_of_mem (List.mem_append_right L List.mem_cons_self)
    exact ⟨E,List.mem_cons_self,E.plus T,hc,detects_of_increment W Y he ((not_lt.mp hr).trans_lt hu)⟩

variable {hb : B.M.StableOverAlgebraics} {Z : Subvariety B.X} {n : ℕ}
    (F : SweepChart hb n Z) (i : Fin F.piece.B.n)

theorem SweepChart.letter_eq (j : Fin n) :
    adjoint (pullback (F.regular i) (letter (F.offset i) (F.cut_ne i) j)) =
      pullback (F.parameter_regular i j) ellipticEnd := by
  rw [letter_eq_pull]
  rfl

theorem SweepChart.detector (V : WeightedVariation F.piece.B.M 0) (hV : C.accepts F.stable V)
    (hv : Varies (F.π i) (whole F.piece.B.X)) (hn : V.V.data.a (whole F.piece.B.X) < n) :
    ∃ (t : Fin n) (U : WeightedVariation F.piece.B.M 0), C.accepts F.stable U ∧
      Detects V (whole F.piece.B.X) U (pullback (F.parameter_regular i t) ellipticEnd) := by
  let b := F.offset i
  let h := F.cut_ne i
  let L := List.ofFn (letter b h)
  let K := L.map (pullback (F.regular i))
  let J := K.map adjoint
  let R := whole F.piece.B.X
  have hf := hv.full (F.regular i) (dimension _ _).le
  have hr : (sum K).V.data.a R = (sum L).V.data.a (whole (Amplify.base b h).X) := by
    rw [show sum K = pullback (F.regular i) (sum L) from (pullback_sum ..).symm]
    exact ((sum L).V.pullback_ranks _ (Amplify.base b h).smooth R).2.trans (congrArg _ hf)
  have hJ : V.V.data.a R < (sum J).V.data.a R :=
    (hn.trans_le (letters_rank b h)).trans_eq (hr.symm.trans (domain_adjoint_list K R))
  have he (E) (hE : E ∈ J) : ∃ t, E = pullback (F.parameter_regular i t) ellipticEnd := by
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hE
    obtain ⟨H,hH,rfl⟩ := List.mem_map.mp hG
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hH
    exact ⟨t,F.letter_eq i t⟩
  have hp (E) (hE : E ∈ J) (T) (hT : C.accepts F.stable T) : C.accepts F.stable (E.plus T) := by
    obtain ⟨t,rfl⟩ := he E hE
    exact C.prepend F.stable (F.parameter_regular i t) (F.parameter_act i t) T hT
  obtain ⟨E,hE,U,hU,hd⟩ := (prepend_detector C hV R J hp).2
    (hJ.trans_le ((quotient_of_sublist (List.sublist_append_left J [V])).orbit_le R))
  obtain ⟨t,rfl⟩ := he E hE
  exact ⟨t,U,hU,hd⟩

end
end ZilberPink.Coordinates.RankOneProducts
