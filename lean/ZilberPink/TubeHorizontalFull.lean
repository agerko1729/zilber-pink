import ZilberPink.TubeHorizontalMonodromy
import ZilberPink.TubeHorizontalTorus

/-! Fullness persists at every transported realization near an injective puncture tuple with a full reference. -/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Set Filter Function Matrix Coordinates ClosedFamily PathCover AffineLine BoundaryFamily
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open PuncturedLine
variable {P : Finset ℂ} {x : punctured P} {S : Set (Path x x)} {V : Variation (model P) r}
  {l : ℕ} {u : Fin l → ℂ}

theorem near_full (hs : S.Finite) (hg : Generates S) (hi : Injective u) (he : Finset.univ.image u=P)
    (hV : V.FullMonodromyLie (smooth P) (ClosedFamily.mark x)) :
    ∀ᶠ v in 𝓝 u, ∀ (D : Finset ℂ), Finset.univ.image v = D →
      ∀ (W : Variation (model D) r) (b : punctured D) (f : Path x x → Path b b),
        Transported V x S W b f → W.FullMonodromyLie (smooth D) (ClosedFamily.mark b) := by
  let z := ClosedFamily.mark x
  let B := V.H z z
  have hB := V.polarized z z (V.covers z)
  have hm := (V.rational_algebraicMonodromy z).torus_le_near_normalizer hB (hV.torus_le_at z) hB.basis (fun _ => rfl)
  have h₀ : carry V.label B (parts V.label B) = B := by rw [carry,(splits_parts hB).align_self,one_mul]
  have hc : Tendsto (carry V.label B) (𝓝 (parts V.label B)) (𝓝 B) := by
    simpa only [h₀] using (continuous_carry (a:=V.label) (B:=B)).tendsto (parts V.label B)
  have ht := ((ClosedFamily.Good.self hB).near).and (hc.eventually hm)
  have hf := (near_parts hs hg hi he (.refl x) hV).fixed
    (show _ ∈ 𝓝 (parts V.label (along V (.refl x))) from by rw [along_constant];exact ht)
  filter_upwards [hf] with v hv D hD W b f hW
  have h := hv D hD W b b f hW (.refl b) (fun _ => hW.1)
  rw [along_constant] at h
  let y := ClosedFamily.mark b
  have hw := hW.2.1
  have ha := hW.2.2.1
  have hQ : W.Q y = V.Q z := hW.2.2.2.1
  have he : W.algebraicMonodromy y = V.algebraicMonodromy z := hW.algebraicMonodromy_eq hg
  have hC := W.polarized y y (W.covers y)
  have hn := (W.torus_subset_genericGroup y).trans (W.normalMonodromy_smooth (smooth D) y)
  apply (W.fullMonodromyLie_iff_torus_at (smooth D) y).mpr
  rw [hw,ha,hQ] at hC
  rw [hw,ha,he] at hn ⊢
  exact h.2 _ hC (h.1.carried hB hC).2 hn

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
