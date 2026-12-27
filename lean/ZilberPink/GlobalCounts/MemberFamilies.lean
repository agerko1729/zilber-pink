import ZilberPink.GlobalCounts.Members
import ZilberPink.GradingProjectorBound

/-! # Geometric finiteness with uniform projector bounds -/

namespace ZilberPink.Coordinates.GradingProjector
open Set
noncomputable section
variable {B : ModelObj} {r : ℕ} (J : Variation B.M r)
local notation "Var" => Subvariety B.X

/-- Reduce to a finite list of ambient members. If `R Z T` fails
in an ambient member `T`, supply a certificate at one generic point
of `Z`. The clearing bound must be uniform for fixed `T`.
-/
theorem finite_list_of_certificates (A : Set Var) (R : Var → Var → Prop)
    {D : Set B.X} (hD : IsClosed D)
    (h : ∀ T ∈ inside D, ∃ N, ∀ Z ∈ A, Z ≤ T → ¬ R Z T →
      ∃ x ∈ (Z : Set B.X), J.dimPointLie x = J.data.g Z ∧ Cert J x N (J.data.a T - 1)) :
    ∃ F : Set Var, F.Finite ∧ F ⊆ inside D ∧ ∀ Z ∈ A, Z ∈ inside D → ∃ T ∈ F, Z ≤ T ∧ R Z T := by
  classical
  letI := B.M.noetherian
  letI : WellFoundedLT Var :=
    StrictMono.wellFoundedLT (f := fun T : Var => (⟨T, T.isClosed⟩ : TopologicalSpace.Closeds B.X))
      (fun _ _ h => h)
  have ha (Y : Var) (hy : Y ∈ inside D) :
      ∃ F : Set Var, F.Finite ∧ F ⊆ inside D ∧ ∀ Z ∈ A, Z ≤ Y → ∃ T ∈ F, Z ≤ T ∧ R Z T := by
    induction Y using (wellFounded_lt (α := Var)).induction with
    | h Y ih =>
      let S := {Z ∈ A | Z ≤ Y ∧ ¬ R Z Y}
      have hb : Bound J Y (locus S) := by
        obtain ⟨N, hN⟩ := h Y hy
        refine ⟨N, fun y hh => ?_⟩
        obtain ⟨Z, ⟨hz, hi, hr⟩, hh⟩ := mem_iUnion₂.mp hh
        obtain ⟨x, hx, hg, hc⟩ := hN Z hz hi hr
        exact hc.of_generic hx hg hh
      have hs : locus S ⊆ (Y : Set B.X) := by
        intro x hx
        obtain ⟨Z, hz, hx⟩ := mem_iUnion₂.mp hx
        exact hz.2.1 hx
      let C := closure (locus S)
      have hc : C ⊂ (Y : Set B.X) :=
        lt_iff_le_not_ge.mpr ⟨closure_minimal hs Y.isClosed, hb.nonDense hs⟩
      let M := maximalMembers (inside C)
      letI : Finite ↥M := (finite_maximalMembers_inside isClosed_closure).to_subtype
      have hl (W : ↥M) : W.val < Y := show (W.val : Set B.X) ⊂ _ from lt_of_le_of_lt W.property.1 hc
      choose F hf hi he using fun W : ↥M => ih W.val (hl W) (Subset.trans (hl W).le hy)
      refine ⟨insert Y (⋃ W, F W), (finite_iUnion hf).insert Y, insert_subset hy (iUnion_subset hi),
        fun Z hz hzy => ?_⟩
      by_cases hh : R Z Y
      · exact ⟨Y, mem_insert _ _, hzy, hh⟩
      have hZ : Z ∈ inside C := fun _ hx => subset_closure (mem_iUnion₂.mpr ⟨Z, ⟨hz, hzy, hh⟩, hx⟩)
      obtain ⟨W, hw, hzw⟩ := exists_maximal_inside isClosed_closure hZ
      obtain ⟨T, ht, hzt, hr⟩ := he ⟨W, hw⟩ Z hz hzw
      exact ⟨T, Or.inr (mem_iUnion_of_mem ⟨W, hw⟩ ht), hzt, hr⟩
  let M := maximalMembers (inside D)
  letI : Finite ↥M := (finite_maximalMembers_inside hD).to_subtype
  choose F hf hi he using fun T : ↥M => ha T.val T.property.1
  refine ⟨⋃ T, F T, finite_iUnion hf, iUnion_subset hi, fun Z hz hZ => ?_⟩
  obtain ⟨T, ht, hzt⟩ := exists_maximal_inside hD hZ
  obtain ⟨W, hw, hzw, hr⟩ := he ⟨T, ht⟩ Z hz hzt
  exact ⟨W, mem_iUnion_of_mem ⟨T, ht⟩ hw, hzw, hr⟩

theorem finite_of_certificates {D : Set B.X} (hD : IsClosed D) {A : Set Var} (ha : A ⊆ inside D)
    (h : ∀ T ∈ inside D, ∃ N, ∀ Z ∈ A, Z < T →
      ∃ x ∈ (Z : Set B.X), J.dimPointLie x = J.data.g Z ∧ Cert J x N (J.data.a T - 1)) :
    A.Finite := by
  obtain ⟨F, hf, _, he⟩ := finite_list_of_certificates J A (· = ·) hD (by
    intro T ht
    obtain ⟨N, hN⟩ := h T ht
    exact ⟨N, fun Z hz hl hn => hN Z hz (lt_of_le_of_ne hl hn)⟩)
  refine hf.subset fun Z hz => ?_
  obtain ⟨T, ht, _, rfl⟩ := he Z hz (ha hz)
  exact ht

end
end ZilberPink.Coordinates.GradingProjector

namespace ZilberPink.Coordinates.GradingProjector
open Set
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {D : Set B.X} {Z : Subvariety B.X} {N : ℕ}

theorem MemberBound.optimal (h : MemberBound V D Z N) (hz : Z ∈ inside D) :
    Z ∈ optima V.data.e (inside D) := by
  obtain ⟨x, hx, ha, s, hc, hi⟩ := h
  obtain ⟨y, hy, hm⟩ := (V.domain_isGreatest Z).1
  have hs := (hc.of_generic hx ha hy).rank_le
  rw [hm] at hs
  refine ⟨hz, fun W hW hl => ?_⟩
  have := hi W hW hl
  rw [Variation.source_defect_sdim]
  omega

end ZilberPink.Coordinates.GradingProjector

namespace ZilberPink.Data
open Set
variable {α : Type*} [PartialOrder α] {β : Type*} {D : Data α β}

theorem numerical_gap (h : D.Bounds) {x y : α} (hx : x ∈ maximalMembers D.numerical) (hxy : x < y) :
    D.δ D.base + D.p x ≤ D.e y + D.dim x := by
  obtain ⟨c, hc, hyc, hg⟩ := exists_special h y
  have hδc : D.δ D.base ≤ D.δ c :=
    le_of_not_gt (fun hh => hx.2 c ⟨hc, hh⟩ (lt_of_lt_of_le hxy hyc))
  have ha := h.domain_eq hyc hg.symm
  have hp := h.period_mono hyc
  have hf := h.fiber_le hx.1.1 hxy.le
  unfold δ at hδc
  unfold e δ
  omega

end ZilberPink.Data
