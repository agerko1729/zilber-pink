import ZilberPink.BKUTorusDensity
import ZilberPink.BKUAnchorMonodromyRank

/-!
# A rational return at a point of orbit rank zero

Every element of the point group fixes the central flag. If all
rational elements also fixed the flag germs then they would centralize
the generic group. Density would force the generic Lie algebra to
centralize the Hodge grading, contradicting positive orbit dimension.
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B T : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem Polarized.step_eq_of_rank_zero (hB : Polarized w a Q B)
    (h₀ : Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis)) = 0)
    (ht : T ∈ pointGroup w a B) (p : ℤ) : step a (T * B) p = step a B p := by
  let G := rational_pointGroup w a B hB.basis
  have h (X : Mat r) (hx : X ∈ pointGroup w a B) : X ∈ parabolic a B :=
    EndHodge.parabolic_of_commute_grade hB.basis X (hB.commute_grade_pointGroup_of_rank_zero h₀ hx).symm.eq
  rw [show step a (T * B) p = T.mulVec '' step a B p from columnSpace_mul ..]
  apply Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact h _ ht p v hv
  intro v hv
  obtain ⟨S,hS,he,_⟩ := G.inverse_mem _ ht
  exact ⟨S.mulVec v, h _ hS p v hv, by rw [Matrix.mulVec_mulVec,he,Matrix.one_mulVec]⟩

private theorem lie_commutes {G : Set (Mat r)} (h : ∀ A ∈ G, Commute T A)
    {Z : Mat r} (hz : Z ∈ lie G) : Commute T Z := by
  have he : G ⊆ ((GradeProjection.bracket T).ker : Set (Mat r)) :=
    fun A hA => sub_eq_zero.mpr (h A hA).eq
  exact sub_eq_zero.mp (lie_subset_submodule he hz)

theorem Polarized.exists_noncentral_rational (hB : Polarized w a Q B)
    (h₀ : Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis)) = 0)
    {G : Set (Mat r)} (hG : RationalGroup G)
    (hr : 0 < Filtered.rank (parabolicSpace a B) (lieSpace hG)) :
    ∃ e : RationalChange r, e.l ∈ pointGroup w a B ∧ ∃ T ∈ G, ¬ Commute T e.l := by
  by_contra! h
  have hc (U : Mat r) (hu : U ∈ G) : Commute (grade w a B) U := by
    have hg : ∀ A ∈ pointGroup w a B, Commute U A := by
      rw [←hB.frameClosure_rational_pointGroup h₀]
      intro A hA
      refine RankZeroTorus.commute_of_mem_closure ?_ hA
      rintro _ ⟨he,e,rfl⟩
      exact h e he U hu
    exact (lie_commutes hg (grade_mem_lie w a B hB.basis)).symm
  have he : lieSpace hG ≤ parabolicSpace a B := fun _ ht =>
    EndHodge.parabolic_of_commute_grade hB.basis _ (lie_commutes hc ht).symm.eq
  exact hr.ne' (Filtered.rank_eq_zero_of_le he)

namespace Variation
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {x : X}

theorem exists_rational_return (hs : M.Smooth) (hx : V.pointOrbitRank x = 0)
    (hr : 0 < V.data.a (whole X)) :
    ∃ e : RationalChange r, e.l ∈ V.markedGroup x x ∧
      (∀ p, step V.label (e.l * V.H x x) p = step V.label (V.H x x) p) ∧
      ¬ M.Near x (fun y => ∀ p, step V.label (e.l * V.H x y) p = step V.label (V.H x y) p) := by
  have hB := V.polarized x x (V.covers x)
  have hd := domain_eq_generic_rank (B:=⟨X,n,M,hs⟩) V x
  obtain ⟨e,he,T,hT,hn⟩ := hB.exists_noncentral_rational hx (V.rational_genericGroup hs x) (hr.trans_eq hd)
  refine ⟨e,he,hB.step_eq_of_rank_zero hx he,fun hh => ?_⟩
  apply hn
  refine V.commute_genericGroup_of_flatFlagGerm hs e ?_ hT
  apply hh.mono
  intro y hy p v hv
  have h : step V.label (e.l * V.H x y) p = e.l.mulVec '' step V.label (V.H x y) p := columnSpace_mul ..
  rw [←hy p,h]
  exact ⟨v,hv,rfl⟩

end Variation
end
end ZilberPink.Coordinates
