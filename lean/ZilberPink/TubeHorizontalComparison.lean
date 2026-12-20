import ZilberPink.TubeHorizontalReturns
import ZilberPink.TubeHorizontalRealization
import ZilberPink.HodgePatchesMarking

/-! The horizontal atlas compares to every full transported witness, irrespective of how the atlas was constructed. -/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Set Filter Function Matrix Coordinates ClosedFamily PathCover AffineLine BoundaryFamily
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open TotalFamily
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : BoundaryFamily.Data E r}
  {s : E} {P : Finset ℂ} {x : punctured P} {S : Set (Path x x)} {F : E × ℂ → Mat r}
  {V : Variation (model P) r} {Γ : Subgroup (RationalChange r)} {O : Set E} {R : Realization V (H.coeff s)}

theorem same_restricted_near (T : TotalFamily.Atlas H F V.weight V.label (form V x) Γ O)
    (hs : s ∈ O) (hc : Center H s F x R) (hS : S.Finite) :
    ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) (D : Finset ℂ) (hd : H.D t = punctured D)
      (W : Variation (model D) r) (b : punctured D) (f : Path x x → Path b b),
      Transported V x S W b f → W.FullMonodromyLie (smooth D) (ClosedFamily.mark b) →
      ∀ (d : punctured D) (δ : Path b d) (p : ℤ),
        step V.label (along (T.restriction ht hd) δ) p = step V.label (along W δ) p := by
  have hh := (eventually_all_finite hS).mpr (fun γ _ => T.loop_near hs hc γ)
  filter_upwards [hh] with t hh ht D hd W b f hW hw d δ p
  obtain ⟨_,hw',ha,hq,hg,he⟩ := hW
  let U := T.restriction ht hd
  have hm (α : Path b b) (hα : α ∈ f '' S) :
      W.loopMatrices (classicalLine D) b (.fromPath (.mk α)) =
        U.loopMatrices (classicalLine D) b (.fromPath (.mk α)) := by
    obtain ⟨γ,hγ,rfl⟩ := hα
    exact (he γ hγ).2.trans (hh γ hγ ht D hd b _ (he γ hγ).1).symm
  have h := same_along_of_generators (W:=U) hg hw hw' ha hq hm δ p
  rw [ha] at h
  exact h

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
