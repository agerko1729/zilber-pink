import ZilberPink.TubeHorizontalComparison
import ZilberPink.TubeHorizontalDisk
import ZilberPink.TubeHorizontalFrame
import ZilberPink.LowFamilySection

/-! Horizontal frames for all full realizations of the same local marked system over a parameter ball. -/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Set Filter Function Matrix Coordinates ClosedFamily PathCover AffineLine BoundaryFamily
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open TotalFamily
variable {k q l : ℕ} {L : Vec k → Finset ℂ} {i : Vec k} {P : Finset ℂ} {x y : punctured P}
  {S : Set (Path x x)} {V : Variation (model P) r}

theorem ExtendsLocally.horizontal_near (h : ExtendsLocally V x L i) (hS : S.Finite) (γ : Path x y) :
    ∃ B : Vec k × ℂ → Mat r,
      (∀ᶠ p in 𝓝 (i,y.val), AnalyticAt ℂ B p ∧ B p ∈ polarizedFrames V.weight V.label (form V x) ∧
        ∀ v, TotalFamily.velocity B v p ∈ endFiltration V.label (B p) (-1)) ∧
      ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝 i, ∀ D, L t = D →
        ∀ (W : Variation (model D) r) (b c : punctured D) (f : Path x x → Path b b),
          Transported V x S W b f → W.FullMonodromyLie (smooth D) (ClosedFamily.mark b) →
          ∀ δ : Path b c, (∀ j, (δ j).val = (γ j).val) → ∀ (d : punctured D) (η : Path c d),
            (∀ j, (η j).val ∈ Metric.closedBall y.val R) →
            ∀ p, step V.label (B (t,d.val)) p = step V.label (along W (δ.trans η)) p := by
  obtain ⟨O,H,F,Z,hi,hc,he,T⟩ := h
  obtain ⟨U,hU,R,hR,hpath⟩ := T.exists_path_disk hi hc γ
  refine ⟨flat U F,T.horizontal_branch hi hU,R,hR,?_⟩
  filter_upwards [T.opened.eventually_mem hi,same_restricted_near T hi hc hS,hpath]
    with t ht hv hm D hD W b c f hw hf δ hδ d η hη p
  have hd : H.D t = punctured D := (he t ht).trans (congrArg punctured hD)
  have ha : AnalyticOnNhd ℂ (H.coeff t) (punctured D) := hd ▸ (T.fiber t ht).regular.fibers.self_of_nhds.1
  have hh := flat_steps_of_move (T.adapted ht hd) ha (δ.trans η) p
  rw [hm ht D hd ha b c d δ hδ η hη] at hh
  exact hh.trans (hv ht D hd W b f hw hf d (δ.trans η) p)

namespace Exceptional

open ProjectionPatches
variable (A : ParameterBall k q) {s : Fin l → Fin q}

theorem horizontal_off_low (hx : IsAlgebraic ℚ x.val) (hi : i ∈ A.U) (hs : deleted s (A.g i) = P)
    (hr : A.g i ∉ lowTuples q k) (hV : V.FullMonodromyLie (smooth P) (ClosedFamily.mark x))
    (hS : S.Finite) (γ : Path x y) :
    ∃ B : Vec k × ℂ → Mat r,
      (∀ᶠ p in 𝓝 (i,y.val), AnalyticAt ℂ B p ∧ B p ∈ polarizedFrames V.weight V.label (form V x) ∧
        ∀ v, TotalFamily.velocity B v p ∈ endFiltration V.label (B p) (-1)) ∧
      ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝 i, ∀ D, deleted s (A.g t) = D →
        ∀ (W : Variation (model D) r) (b c : punctured D) (f : Path x x → Path b b),
          Transported V x S W b f → W.FullMonodromyLie (smooth D) (ClosedFamily.mark b) →
          ∀ δ : Path b c, (∀ j, (δ j).val = (γ j).val) → ∀ (d : punctured D) (η : Path c d),
            (∀ j, (η j).val ∈ Metric.closedBall y.val R) →
            ∀ p, step V.label (B (t,d.val)) p = step V.label (along W (δ.trans η)) p :=
  (total_off_low (V:=V) A hx hi hs hr (noHighFixed_of_full rfl hV.endomorphisms _)).horizontal_near hS γ

end Exceptional

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
