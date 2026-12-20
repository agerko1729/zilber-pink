import ZilberPink.ClosedFamilyContinuity

/-! The algebraic monodromy group is unchanged when a generating alphabet is transported. -/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Set Filter Function Matrix Coordinates ClosedFamily PathCover AffineLine BoundaryFamily
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {P D : Finset ℂ} {x : punctured P} {b : punctured D} {S : Set (Path x x)}
    {V : Variation (model P) r} {W : Variation (model D) r} {f : Path x x → Path b b}

theorem Transported.algebraicMonodromy_eq (h : Transported V x S W b f) (hg : Generates S) :
    W.algebraicMonodromy (ClosedFamily.mark b) = V.algebraicMonodromy (ClosedFamily.mark x) := by
  have he := h.2.2.2.2.2
  have hh : Set.range (W.loopMatrices (classicalLine D) b) = Set.range (V.loopMatrices (classicalLine P) x) := by
    apply Subset.antisymm
    · apply ClosedFamily.range_subset h.2.2.2.2.1
      rintro _ ⟨γ,hγ,rfl⟩
      exact ⟨_,(he γ hγ).2.symm⟩
    · exact ClosedFamily.range_subset hg _ _ fun γ hγ => ⟨_,(he γ hγ).2⟩
  rw [W.loopMatrices_range,V.loopMatrices_range] at hh
  exact congrArg frameClosure hh

theorem along_constant (V : Variation (model P) r) (x : punctured P) :
    along V (.refl x) = V.H (ClosedFamily.mark x) (ClosedFamily.mark x) := by
  rw [along_eq]
  change (V.transportChange (.refl ((model P).point (ClosedFamily.mark x)))).l * _ = _
  rw [V.transportChange_refl_l,one_mul]
  rfl

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
