import ZilberPink.HCComposition
import ZilberPink.MTListSum
import ZilberPink.MRTransport

/-!
# Coordinate projections onto a summand in every marking
-/

namespace ZilberPink.Coordinates.WeightedVariation

open HodgeSum Set
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {w : ℤ}
  (U W : WeightedVariation M w)

/-- A quotient of the Hodge operators in fixed integral coordinates,
compatible with the filtration and with transport along every path. -/
structure MarkedProjection where
  P : MTQuotient U.r W.r
  idx : Fin W.r → Fin U.r
  entries : ∀ A, P.l A = A.submatrix idx idx
  compatible : ∀ x, P.Compatible w U.V.label (U.V.H x x) W.V.label (W.V.H x x)
  projects : ∀ x p, P.q.mulVec '' step U.V.label (U.V.H x x) p = step W.V.label (W.V.H x x) p
  transport : ∀ {x z} (γ : Path (M.point x) (M.point z)),
    P.q * (U.V.transportChange γ).l = (W.V.transportChange γ).l * P.q

namespace MarkedProjection

variable {U W} {T : WeightedVariation M w}

def comp (F : W.MarkedProjection T) (G : U.MarkedProjection W) : U.MarkedProjection T where
  P := F.P.comp G.P
  idx := G.idx ∘ F.idx
  entries A := by
    have he : (F.P.comp G.P).l A = F.P.l (G.P.l A) := by
      simp only [MTQuotient.comp,MTQuotient.l_apply,Matrix.mul_assoc]
    rw [he,F.entries,G.entries]
    rfl
  compatible x := (F.compatible x).comp (G.compatible x)
  projects x p := by
    change (F.P.q * G.P.q).mulVec '' _ = _
    rw [← F.projects,← G.projects,image_image]
    simp only [Matrix.mulVec_mulVec]
  transport γ := by
    change F.P.q * G.P.q * _ = _ * (F.P.q * G.P.q)
    rw [Matrix.mul_assoc,G.transport,← Matrix.mul_assoc,F.transport,Matrix.mul_assoc]

private theorem entries_index {r s : ℕ} (e : Fin s ↪ Fin r) (A : Mat r) :
    (MTQuotient.byIndex e).l A = A.submatrix e e := by
  ext i j
  simp [MTQuotient.l_apply,MTQuotient.byIndex,Matrix.mul_apply]

variable (U W)

def fst : (U.plus W).MarkedProjection U where
  P := projLeft U.r W.r
  idx := Fin.castAdd W.r
  entries := entries_index _
  compatible x := by
    have h := U.V.directSum_compatible_left W.V (U.weight.trans W.weight.symm) ((U.plus W).V.covers x)
    rw [show (U.V.directSum W.V (U.weight.trans W.weight.symm)).weight = w from U.weight] at h
    exact h
  projects x p := by
    change (projLeft U.r W.r).q.mulVec '' step (Fin.append _ _) (block _ _) p = _
    rw [show (projLeft U.r W.r).q.mulVec = left from funext (MTQuotient.byIndex_mulVec _)]
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ((mem_step ..).mp hu).1
    intro hv
    refine ⟨Fin.append v 0,(mem_step ..).mpr ?_,left_append ..⟩
    rw [left_append,right_append]
    exact ⟨hv,zero_in_columnSpace ..⟩
  transport γ := by
    rw [show ((U.plus W).V.transportChange γ).l = _ from
      U.V.directSum_transport W.V (U.weight.trans W.weight.symm) γ]
    exact project_left (U.V.transportChange γ).l (W.V.transportChange γ).l

def snd : (U.plus W).MarkedProjection W where
  P := projRight U.r W.r
  idx := Fin.natAdd U.r
  entries := entries_index _
  compatible x := by
    have h := U.V.directSum_compatible_right W.V (U.weight.trans W.weight.symm) ((U.plus W).V.covers x)
    rw [show (U.V.directSum W.V (U.weight.trans W.weight.symm)).weight = w from U.weight] at h
    exact h
  projects x p := by
    change (projRight U.r W.r).q.mulVec '' step (Fin.append _ _) (block _ _) p = _
    rw [show (projRight U.r W.r).q.mulVec = right from funext (MTQuotient.byIndex_mulVec _)]
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ((mem_step ..).mp hu).2
    intro hv
    refine ⟨Fin.append 0 v,(mem_step ..).mpr ?_,right_append ..⟩
    rw [left_append,right_append]
    exact ⟨zero_in_columnSpace ..,hv⟩
  transport γ := by
    rw [show ((U.plus W).V.transportChange γ).l = _ from
      U.V.directSum_transport W.V (U.weight.trans W.weight.symm) γ]
    exact project_right (U.V.transportChange γ).l (W.V.transportChange γ).l

theorem of_mem {L : List (WeightedVariation M w)} (h : U ∈ L) : Nonempty ((sum L).MarkedProjection U) := by
  induction L with
  | nil => simp at h
  | cons T L ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨fst U (sum L)⟩
    obtain ⟨F⟩ := ih h
    exact ⟨F.comp (snd T (sum L))⟩

end MarkedProjection
end
end ZilberPink.Coordinates.WeightedVariation
