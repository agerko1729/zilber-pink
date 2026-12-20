import ZilberPink.SpinDimensionConjugate
import ZilberPink.QuadraticSliceMonodromy
import ZilberPink.PermutedSpinSystem

/-! Ternary factors under a change of marking or a regular map surjective on based loops. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Matrix Module Coordinates Set Function
noncomputable section

variable {A B : ModelObj} {r : ℕ} {V : Variation A.M r} {W : Variation B.M r} {x : A.X} {y : B.X}
    {D : V.MonodromySplit A.smooth x} {E : W.MonodromySplit B.smooth y}

theorem TernaryIdeals.iff_of_lie_eq (z : A.X)
    (he : lie (V.algebraicMonodromy z) = lie (W.algebraicMonodromy y)) :
    TernaryIdeals D ↔ TernaryIdeals E := by
  letI := A.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (A.M.point x) (A.M.point z)
  let T := V.transportChange γ
  have hf : MapsTo T.act (lie (V.algebraicMonodromy x)) (lie (W.algebraicMonodromy y)) := by
    rw [←he]
    exact T.maps_lie (V.transport_maps_algebraicMonodromy γ)
  have hg : MapsTo T.reverse.act (lie (W.algebraicMonodromy y)) (lie (V.algebraicMonodromy x)) := by
    rw [←he]
    have hh := V.transport_maps_algebraicMonodromy γ.symm
    rw [V.transportChange_symm] at hh
    exact T.reverse.maps_lie hh
  exact ⟨fun h => h.of_conjugate T hf hg,fun h => h.of_conjugate T.reverse hg hf⟩

theorem TernaryIdeals.change_mark (h : TernaryIdeals D) {z : A.X} (E : V.MonodromySplit A.smooth z) :
    TernaryIdeals E :=
  (TernaryIdeals.iff_of_lie_eq z rfl).mp h

theorem TernaryIdeals.iff_of_finite_index {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f)
    (hl : ((V.pullback hf).monodromyGroup y).relIndex (V.monodromyGroup (f y)) ≠ 0)
    (E : (V.pullback hf).MonodromySplit B.smooth y) : TernaryIdeals D ↔ TernaryIdeals E :=
  TernaryIdeals.iff_of_lie_eq (f y) (lie_matrixClosure_eq (V.pullback_monodromyGroup_le hf y) hl).symm

theorem TernaryIdeals.pullback_iff {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f)
    (hl : Surjective (FundamentalGroup.map hf.onPoints (B.M.point y)))
    (E : (V.pullback hf).MonodromySplit B.smooth y) : TernaryIdeals D ↔ TernaryIdeals E := by
  apply TernaryIdeals.iff_of_lie_eq (f y)
  rw [Variation.algebraicMonodromy,Variation.algebraicMonodromy,V.pullback_monodromyGroup_of_surjective hf y hl]

theorem TernaryIdeals.pullback_of_loops (h : TernaryIdeals D) {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f)
    (hl : ∀ u, Surjective (FundamentalGroup.map hf.onPoints (B.M.point u)))
    (E : (V.pullback hf).MonodromySplit B.smooth y) : TernaryIdeals E :=
  (TernaryIdeals.pullback_iff hf (hl y) E).mp h

theorem TernaryIdeals.exists_line_pullback (h : TernaryIdeals D) {P : Finset ℂ} {f : AffineLine.Space P → A.X}
    (hf : (AffineLine.model P).RegularInCharts A.M f)
    (hl : ∀ u, Surjective (FundamentalGroup.map hf.onPoints ((AffineLine.model P).point u))) (u : AffineLine.Space P) :
    ∃ E : (V.pullback hf).MonodromySplit (AffineLine.smooth P) u, Permuted.TernaryIdeals E := by
  obtain ⟨E⟩ := (V.pullback hf).exists_monodromySplit_smooth (AffineLine.smooth P) u
  exact ⟨E,h.pullback_of_loops (B:=ClosedFamily.plane P) hf hl E⟩

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
