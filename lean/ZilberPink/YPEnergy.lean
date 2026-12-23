import ZilberPink.YHBase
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

/-!
## Reindexing the cover and the representation

An equivariant homeomorphism of covers over the
identity of the base preserves the functions that
occur as densities of smooth equivariant metrics.
-/

namespace ZilberPink.Energy.Hermitian

open Set Filter
open scoped Topology

variable {F G Ω Λ : Type*} [Group F] [Group G] [TopologicalSpace Ω] [TopologicalSpace Λ]
    (X : FlatCover F Ω) (Y : FlatCover G Λ)

structure CoverIso where
  space : Ω ≃ₜ Λ
  group : F ≃* G
  coord : ∀ p, Y.z (space p) = X.z p
  deck : ∀ a p, space (X.deck a p) = Y.deck (group a) (space p)

namespace CoverIso

variable {X Y} (I : CoverIso X Y)

def symm : CoverIso Y X where
  space := I.space.symm
  group := I.group.symm
  coord p := by rw [← I.coord,Homeomorph.apply_symm_apply]
  deck a p := by
    apply I.space.injective
    rw [Homeomorph.apply_symm_apply,I.deck,MulEquiv.apply_symm_apply,Homeomorph.apply_symm_apply]

variable {r : ℕ} {ρ : F →* Mat r} {τ : G →* Mat r}
    (h : ∀ a, τ (I.group a) = ρ a)

noncomputable def metric (M : FlatMetric Y τ) : FlatMetric X ρ where
  value := M.value ∘ I.space
  pos p := M.pos (I.space p)
  localForm p := M.localForm (I.space p)
  smooth p := by rw [← I.coord]; exact M.smooth (I.space p)
  agrees p := by
    filter_upwards [I.space.continuous.continuousAt.eventually (M.agrees (I.space p))] with q hq
    exact hq.trans (congrArg (M.localForm (I.space p)) (I.coord q))
  equivariant a p := by
    dsimp only [Function.comp_apply]
    rw [I.deck,M.equivariant,h]

theorem metric_density (M : FlatMetric Y τ) : (I.metric h M).baseDensity = M.baseDensity := by
  funext z
  by_cases ht : ∃ p, X.z p = z
  · obtain ⟨p,rfl⟩ := ht
    rw [FlatMetric.baseDensity_eq,← I.coord,FlatMetric.baseDensity_eq]
    rfl
  have hy : ¬ ∃ p, Y.z p = z := by
    rintro ⟨p,hp⟩
    exact ht ⟨I.symm.space p,(I.symm.coord p).trans hp⟩
  simp only [FlatMetric.baseDensity,dif_neg ht,dif_neg hy]

include I h

theorem densities_eq :
    range (FlatMetric.baseDensity (X := X) (ρ := ρ)) = range (FlatMetric.baseDensity (X := Y) (ρ := τ)) := by
  have hh (a : G) : ρ (I.symm.group a) = τ a := by
    rw [← h]
    exact congrArg τ (I.group.apply_symm_apply a)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨M,rfl⟩
    exact ⟨I.symm.metric hh M,I.symm.metric_density hh M⟩
  rintro _ ⟨M,rfl⟩
  exact ⟨I.metric h M,I.metric_density h M⟩

end CoverIso
end ZilberPink.Energy.Hermitian

/-! ## Energy after changing the base point -/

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
