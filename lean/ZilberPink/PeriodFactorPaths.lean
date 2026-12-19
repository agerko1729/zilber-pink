import ZilberPink.PeriodFactorPullback
import ZilberPink.MUFlat

/-!
# When a pathwise comparison is globally flat

The ambiguity is a loop fixing the Hodge flag at its base.
Any variation preserving these pathwise identifications and
killing the stabilizing loops has a single global identification.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X T : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x y z : X}

def FlagPath (γ : Path (M.point x) (M.point y)) : Prop :=
  ∀ p, (V.transportChange γ).l.mulVec '' step V.label (V.H x x) p = step V.label (V.H y y) p

theorem FlagPath.symm {V : Variation M r} {γ : Path (M.point x) (M.point y)} (h : V.FlagPath γ) :
    V.FlagPath γ.symm := by
  intro p
  rw [V.transportChange_symm]
  exact (V.transportChange γ).reverse_image (h p)

theorem FlagPath.trans {V : Variation M r} {γ : Path (M.point x) (M.point y)} {δ : Path (M.point y) (M.point z)}
    (h : V.FlagPath γ) (h' : V.FlagPath δ) : V.FlagPath (γ.trans δ) := by
  intro p
  rw [V.transportChange_trans,RationalChange.comp_image,h p,h' p]

variable [TopologicalSpace T] {m : ℕ} {N : ProjectiveModel T m}
    {f g : T → X} (hf : N.RegularInCharts M f) (hg : N.RegularInCharts M g)
    {t u : T} (β : Path (M.point (f t)) (M.point (g t)))

/-- Move to the reference pair, cross by the chosen path,
and return to the desired pair. -/
noncomputable def comparisonPath (γ : Path (N.point u) (N.point t)) :
    Path (M.point (f u)) (M.point (g u)) := ((hf.onPath γ).trans β).trans (hg.onPath γ).symm

theorem comparisonPath_transport (γ : Path (N.point u) (N.point t)) :
    V.transportChange (comparisonPath hf hg β γ) =
      ((V.pullback hg).transportChange γ)⁻¹ * V.transportChange β * (V.pullback hf).transportChange γ := by
  rw [comparisonPath,transportChange_trans_mul,transportChange_trans_mul,transportChange_symm,
    pullback_transportChange,pullback_transportChange,mul_assoc]

theorem comparisonPath_flag (h : (V.pullback hf).PathIdentification (V.pullback hg) t (V.transportChange β))
    (γ : Path (N.point u) (N.point t)) : V.FlagPath (comparisonPath hf hg β γ) := by
  unfold FlagPath
  rw [V.comparisonPath_transport]
  exact (h.along γ).2.2

theorem referencePath_flag (h : (V.pullback hf).PathIdentification (V.pullback hg) t (V.transportChange β)) :
    V.FlagPath β := by
  have he := h.along (.refl _)
  simp only [transportChange_refl,inv_one,one_mul,mul_one] at he
  exact he.2.2

theorem flat_of_comparisonPaths [IrreducibleSpace T]
    (h : (V.pullback hf).PathIdentification (V.pullback hg) t (V.transportChange β)) (W : Variation M s)
    (hW : ∀ x y (γ : Path (M.point x) (M.point y)), V.FlagPath γ → W.FlagPath γ)
    (hk : ∀ γ : Path (M.point (f t)) (M.point (f t)), V.FlagPath γ → W.transportChange γ = 1) :
    ∃! F : T → RationalChange s, F t = W.transportChange β ∧
      (W.pullback hf).FlatIdentification (W.pullback hg) F ∧
      ∀ u, F u ∈ integralFlagTransports W.label (W.Q (f u)) (W.Q (g u)) (W.H (f u) (f u)) (W.H (g u) (g u)) := by
  let P := W.pullback hf
  let Q := W.pullback hg
  have hl (γ : Path (N.point t) (N.point t)) :
      (W.transportChange β).l * (P.transportChange γ).l = (Q.transportChange γ).l * (W.transportChange β).l := by
    have hm := hk _ ((V.comparisonPath_flag hf hg β h γ).trans (V.referencePath_flag hf hg β h).symm)
    rw [transportChange_trans_mul,transportChange_symm,comparisonPath_transport,mul_assoc] at hm
    exact congrArg RationalChange.l (inv_mul_eq_iff_eq_mul.mp (inv_mul_eq_one.mp hm).symm)
  obtain ⟨F,⟨h₀,hF⟩,hu⟩ := existsUnique_flatIdentification (V := P) (W := Q) hl
  refine ⟨F,⟨h₀,hF,fun u => ?_⟩,fun _ hh => hu _ ⟨hh.1,hh.2.1⟩⟩
  letI := N.pathConnected_points
  let γ := PathConnectedSpace.somePath (N.point u) (N.point t)
  let δ := comparisonPath hf hg β γ
  have he : F u = W.transportChange δ := by
    rw [W.comparisonPath_transport,mul_assoc,← h₀]
    exact (inv_mul_eq_iff_eq_mul.mpr (hF u t γ)).symm
  rw [he]
  exact ⟨W.transportChange_integral δ,W.transportChange_isometry δ,hW _ _ δ (V.comparisonPath_flag hf hg β h γ)⟩

end ZilberPink.Coordinates.Variation
