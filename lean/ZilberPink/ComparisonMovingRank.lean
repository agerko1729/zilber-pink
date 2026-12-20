import ZilberPink.ComparisonMovingPattern
import ZilberPink.ComparisonOrbitMarkings
import ZilberPink.SampleOrbitRank

/-!
# A modular pattern realizes the maximal point group dimension
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates Factors Set UpperCharts CM
noncomputable section

variable {I : Type} [Finite I] {u v : I → ℂ}

private theorem classes_le (h : ∀ i, QuadraticSlope (u i) → QuadraticSlope (v i))
    (he : ∀ i j, Related (u i) (u j) → Related (v i) (v j)) : (classes v).ncard ≤ (classes u).ncard := by
  classical
  choose f hf hc using (show ∀ c : classes v, ∃ i, ¬ QuadraticSlope (v i) ∧
    {j | Related (v i) (v j)} = c.val from fun c => c.property)
  let g : classes v → classes u := fun c =>
    ⟨{j | Related (u (f c)) (u j)},⟨f c,mt (h _) (hf c),rfl⟩⟩
  have hi : Function.Injective g := by
    intro b c hh
    apply Subtype.ext
    rw [← hc b,← hc c]
    exact (same_class_iff v _ _).mpr (he _ _ ((same_class_iff u _ _).mp (congrArg Subtype.val hh)))
  simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective g hi

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {Q : Matrix (Fin r) (Fin r) ℚ} {Z : Subvariety X} {x : X}

theorem MarkedBlocks.rank (h : MarkedBlocks V Q x u) (hw : V.weight = 1) :
    V.pointOrbitRank x = (classes u).ncard := by
  obtain ⟨e,_,_,hp,P,_⟩ := h
  have hB := (V.polarized x x (V.covers x)).basis
  have he : e.act '' pointGroup 1 V.label (V.H x x) = pointGroup 1 V.label (e.l * V.H x x) :=
    e.pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)
  have ht := e.rank_of_group_image (rational_pointGroup 1 V.label (V.H x x) hB)
    (rational_pointGroup 1 V.label _ hp.basis) he V.label (V.H x x)
  unfold Variation.pointOrbitRank Variation.pointLieSpace
  simp only [hw]
  exact ht.symm.trans P.orbit_rank

theorem quadratic_j_algebraic {u : ℂ} (hu : 0 < u.im) (hq : QuadraticSlope u) :
    IsAlgebraic ℚ (Delta.J u + 768) := by
  obtain ⟨m,_,hm⟩ := exists_primitivePoints hu hq
  have hi : IsIntegral ℚ (Delta.J u) := (Delta.integral_points (primitivePoints_subset _ hm)).tower_top
  exact hi.isAlgebraic.add (by simpa using isAlgebraic_algebraMap (A:=ℂ) (768:ℚ))

variable [IrreducibleSpace X] {U : I → UpperCharts M}

theorem ValuePattern.maximal (h : ValuePattern U Z x) (hs : M.Smooth) (hw : V.weight = 1)
    (hU : ∀ x, MarkedBlocks V Q x (fun i => (U i).value x x)) : V.dimPointLie x = V.data.g Z := by
  apply V.group_of_max_orbit_smooth hs h.mem
  apply le_antisymm ((V.domain_isGreatest Z).2 ⟨x,h.mem,rfl⟩)
  obtain ⟨y,hy,he⟩ := (V.domain_isGreatest Z).1
  rw [← he,(hU x).rank hw,(hU y).rank hw,Nat.cast_le]
  have hp (t i) := (U i).pos t t ((U i).covers t)
  apply classes_le
  · intro i hi
    have ha := h.constant i (quadratic_j_algebraic (hp x i) hi) y hy
    exact Delta.quadratic_of_J_eq (hp y i) (hp x i) hi (add_right_cancel ha)
  intro i j hr
  obtain ⟨_,k,hk,_,ht⟩ := exists_boundedMatch (hp x i) (hp x j) hr
  have ha := h.paired i j k hk ((correspondence_iff_matches hk (hp x i) (hp x j)).mpr ht) hy
  exact BoundedMatch.related (hp y i) (hp y j) ⟨k,hk,le_rfl,(correspondence_iff_matches hk (hp y i) (hp y j)).mp ha⟩

end
end ZilberPink.Legendre.IsogenyHeight
