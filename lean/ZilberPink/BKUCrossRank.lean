import ZilberPink.BKUAnchorCentralizerIdentity
import ZilberPink.BKUAnchorCentralizerOrbit
import ZilberPink.BKUSymmetryGrading

/-!
# The point group and monodromy account for the generic orbit dimension

On the monodromy centralizer the transported torus action is
constant by the fixed part theorem. On the monodromy Lie
algebra its image stays in that Lie algebra by normality.
-/

namespace ZilberPink.Coordinates.Variation

open EndHodge Set
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (z : B.X)

theorem conjugate_of_mem_centralizer {x : B.X} (γ : Path (B.M.point x) (B.M.point z))
    {T : Mat r} (hT : T ∈ V.monodromyCentralizer z) {t : ℂ} (ht : t ≠ 0) :
    let A := torusOperator V.weight V.label (V.transportedFrame γ).val t
    let C := torusOperator V.weight V.label (V.H z z) t
    A * T * A⁻¹ = C * T * C⁻¹ := by
  have h := V.endomorphisms.transportedTorus_of_finiteOrbit_smooth B.smooth
    ((V.mem_monodromyCentralizer_iff z T).mp hT) γ t
  change (torusOperator 0 (EndHodge.label V.label) (V.endomorphisms.transportedFrame γ).val t).mulVec (pack T) =
    (torusOperator 0 (EndHodge.label V.label) (action (V.H z z)) t).mulVec (pack T) at h
  rw [V.endTorus_eq γ ht, ← action_torusOperator V.weight _ (V.polarized z z (V.covers z)).basis ht] at h
  simpa only [action, unpack_mulVec, unpack_pack] using congrArg unpack h

theorem generic_normalizes_of_monodromy {L : Submodule ℂ (Mat r)} (hL : RationalSpace L)
    (hl : lieSpace (V.rational_algebraicMonodromy z) ≤ L) (hu : L ≤ lieSpace (V.rational_genericGroup B.smooth z))
    (ht : hodgeTorus V.weight V.label (V.H z z) ⊆ normalizer L) :
    V.genericGroup z ⊆ normalizer L := by
  letI := B.M.pathConnected_points
  obtain ⟨x, _, hm⟩ := (V.group_isGreatest (whole B.X)).1
  let γ := PathConnectedSpace.somePath (B.M.point x) (B.M.point z)
  let C := V.transportedFrame γ
  have he : V.genericGroup z = pointGroup V.weight V.label C.val :=
    (V.genericGroup_eq_transport B.smooth hm γ).trans
      ((V.transportChange γ).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm))
  have hn := V.normalMonodromy_smooth B.smooth z
  rw [he]
  apply pointGroup_le _ _ _ (rational_normalizer hL)
  rw [hodgeTorus_eq_range _ _ _ C.property]
  rintro _ ⟨⟨t, hne⟩, rfl⟩
  let A := torusOperator V.weight V.label C.val t
  have ha : A ∈ V.genericGroup z := V.torus_transportedFrame γ (torusOperator_mem _ _ _ C.property hne)
  have hg := (V.rational_algebraicMonodromy z).groupNormalizer_le (hn ha)
  refine ⟨hg.1, fun X hX => ?_⟩
  obtain ⟨S, hS, T, hT, rfl⟩ := Submodule.mem_sup.mp (V.mem_monodromy_sup_centralizer B.smooth z hl hX
    (fun _ hh => V.monodromy_bracket_mem z hn (hu hX) hh))
  change A * (S + T) * A⁻¹ ∈ L
  rw [mul_add, add_mul]
  refine L.add_mem (hl (hg.2 S hS)) ?_
  rw [V.conjugate_of_mem_centralizer (B := B) z γ hT.2 hne]
  exact (ht (torusOperator_mem _ _ _ (V.polarized z z (V.covers z)).basis hne)).2 T hT.1

theorem domain_le_monodromy_sup_point :
    V.data.a (whole B.X) ≤ Filtered.rank (parabolicSpace V.label (V.H z z))
      (lieSpace (V.rational_algebraicMonodromy z) ⊔ V.pointLieSpace z) := by
  have hb := (V.polarized z z (V.covers z)).basis
  let G := V.rational_genericGroup B.smooth z
  let H := V.rational_algebraicMonodromy z
  let P := V.markedGroup_rational (V.covers z)
  let L := lieSpace H ⊔ V.pointLieSpace z
  have hp : V.pointLieSpace z ≤ lieSpace G :=
    lieSpace_mono P G (pointGroup_le _ _ _ G (V.torus_subset_genericGroup z))
  have hd : grade V.weight V.label (V.H z z) ∈ V.pointLieSpace z := grade_mem_lie _ _ _ hb
  have hr : RationalSpace L := by
    intro σ T hT
    obtain ⟨A, hA, C, hC, rfl⟩ := Submodule.mem_sup.mp hT
    exact Submodule.mem_sup.mpr ⟨_, H.map_mem_lie σ hA, _, P.map_mem_lie σ hC, by ext; simp⟩
  have ht : hodgeTorus V.weight V.label (V.H z z) ⊆ normalizer L := by
    intro T hT
    have h₁ := H.groupNormalizer_le (V.normalMonodromy_smooth B.smooth z (V.torus_subset_genericGroup z hT))
    have h₂ := GradingLie.point_normalizes hb (GradingLie.rational_lie P) (GradingLie.closed_lie P) hd
      (torus_le_pointGroup _ _ _ hT)
    refine ⟨h₁.1, fun X hX => ?_⟩
    obtain ⟨A, hA, C, hC, rfl⟩ := Submodule.mem_sup.mp hX
    rw [mul_add, add_mul]
    exact Submodule.mem_sup.mpr ⟨_, h₁.2 A hA, _, h₂.2 C hC, rfl⟩
  have hn := V.generic_normalizes_of_monodromy (B := B) z hr le_sup_left
    (sup_le (V.lie_algebraicMonodromy_le B.smooth z) hp) ht
  rw [V.domain_eq_generic_rank (B := B) z]
  exact filtered_rank_le_of_normalizes_grading G hb (hp hd) hn (Submodule.mem_sup_right hd)

end
end ZilberPink.Coordinates.Variation
