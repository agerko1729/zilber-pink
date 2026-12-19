import ZilberPink.YPMetric
import ZilberPink.YPBasepoint
import ZilberPink.YPPlane
import ZilberPink.YFWhole

/-!
# Energy under a change of base point

A path reindexes the fundamental groups and the covers
without changing the complex coordinate. The region of
integration, including the scale of any compact core,
is held fixed.
-/

namespace ZilberPink.Energy.Hermitian.CoverIso

open Set Cut MeasureTheory

variable {F G Ω Λ : Type*} [Group F] [Group G] [TopologicalSpace Ω] [TopologicalSpace Λ]
    {X : FlatCover F Ω} {Y : FlatCover G Λ} (I : CoverIso X Y)
    {r : ℕ} {ρ : F →* Mat r} {τ : G →* Mat r} (h : ∀ a, τ (I.group a) = ρ a)

include I h

theorem compact_eq (P : Finset ℂ) (t : ℝ) : compactEnergy X ρ P t = compactEnergy Y τ P t := by
  let U := core P (sizeScale P.card t) (gapScale P.card t)
  unfold compactEnergy infEnergy
  rw [image_univ,image_univ]
  change sInf (range ((fun f : ℂ → ℝ => ∫ x in U, f x) ∘ FlatMetric.baseDensity (X := X) (ρ := ρ))) =
    sInf (range ((fun f : ℂ → ℝ => ∫ x in U, f x) ∘ FlatMetric.baseDensity (X := Y) (ρ := τ)))
  rw [range_comp,range_comp,I.densities_eq h]

theorem whole_eq (he : X.base = Y.base) : wholeValues X ρ = wholeValues Y τ := by
  ext e
  unfold wholeValues FlatMetric.total
  constructor
  · rintro ⟨M,hi,hm⟩
    obtain ⟨N,hn⟩ := (I.densities_eq h).subset (mem_range_self M)
    exact ⟨N,by rwa [hn,← he],by rwa [hn,← he]⟩
  rintro ⟨M,hi,hm⟩
  obtain ⟨N,hn⟩ := (I.densities_eq h).symm.subset (mem_range_self M)
  exact ⟨N,by rwa [hn,he],by rwa [hn,he]⟩

end ZilberPink.Energy.Hermitian.CoverIso

namespace ZilberPink.PathCover

open Energy.Hermitian Energy.Cut

variable {P : Finset ℂ} {x y : punctured P} (γ : Path x y)

noncomputable def puncturedIso : CoverIso (puncturedCover P x) (puncturedCover P y) where
  space := rebase γ
  group := FundamentalGroup.fundamentalGroupMulEquivOfPath γ
  coord _ := rfl
  deck := rebase_deck γ

variable {r : ℕ} (ρ : FundamentalGroup (punctured P) y →* Mat r)

theorem rebase_compactEnergy (t : ℝ) :
    compactEnergy (puncturedCover P x) (ρ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom) P t =
      compactEnergy (puncturedCover P y) ρ P t :=
  (puncturedIso γ).compact_eq (fun _ => rfl) P t

theorem rebase_wholeValues :
    wholeValues (puncturedCover P x) (ρ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom) =
      wholeValues (puncturedCover P y) ρ :=
  (puncturedIso γ).whole_eq (fun _ => rfl) rfl

end ZilberPink.PathCover
