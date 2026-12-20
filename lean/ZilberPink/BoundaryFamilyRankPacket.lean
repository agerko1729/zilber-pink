import ZilberPink.BoundaryFamilyRankLeaf
import ZilberPink.RealizedFamilySeparation

/-! Positivity and realization on a neighborhood in the specified
Betti level, with no additional stability hypothesis at infinity. -/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Set Filter Function Matrix Coordinates PlaneVariation LogDegree PlaneFlag PathCover FrameTuple FreeCoordinates
open ArithmeticKernel RealizedFamily BoundaryFamily
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r l h n e : ℕ} {P : Finset ℂ} {x : punctured P} {d : Fin r → ℤ}
    {p : Vec (h+r*r)} {C : Specialization.Chart p n} {v : Vec h → Fin l → ℂ}
    {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)}

theorem polyFrame (C : Specialization.Chart p n) (B : FamilyMatrix h r) :
    PolyFrame C (fun y => atBase B (source C y)) := by
  intro i j
  change Poly C (fun y => (B i j).map (Specialization.value (source C y)))
  refine ⟨fun k => ?_,(B i j).natDegree,fun _ => Polynomial.natDegree_map_le⟩
  simpa only [Polynomial.coeff_map] using value_regular C ((B i j).coeff k)

variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

def HodgeChart.splitProfile : SplitProfile C (family C W v x.val N) P (flags C B) d l where
  u := v ∘ source C
  pos := H.poles
  center := H.central
  numerator y := atBase (matrixPart W) (source C y)
  filtered y := atBase B (source C y)
  poly := polyFrame C _
  flag := polyFrame C B
  value _ _ := rfl
  fibers := by
    filter_upwards [H.nearby] with t ht
    dsimp only
    rw [numerator]
    exact ⟨rfl,ht.1.distinct,fun z _ => ht.2.2.basis z,central_clears _ ht.1.denominator,
      matrix_profile _,ht.1.normal⟩

include H in
theorem HodgeChart.polar_leaf {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → Vec n} {s : E}
    (hf : AnalyticAt ℂ f s) (h₀ : f s = 0) (hl : ∀ᶠ y in 𝓝 s, BettiLevel S C W Q e V N (f y)) :
    ∀ᶠ y in 𝓝 s, ∀ z, (family C W v x.val N).Polar V.weight V.label (form V x) (flags C B) (f y) z := by
  obtain ⟨R,hR,ha⟩ := H.realized
  have hd : Center (family C W v x.val N) 0 (flags C B) x R :=
    ⟨congrArg punctured H.central,rfl,hR.symm,ha⟩
  apply H.splitProfile.polar_leaf hd H.regular_family.self_of_nhds hf h₀
  have ht : Tendsto f (𝓝 s) (𝓝 0) := h₀ ▸ hf.continuousAt.tendsto
  filter_upwards [ht.eventually H.criterion,hl] with y hy hl
  exact (hy hl).1

include H in
theorem HodgeChart.polar_near :
    ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t →
      ∀ z, (family C W v x.val N).Polar V.weight V.label (form V x) (flags C B) t z := by
  obtain ⟨k,s,L,_,hh⟩ := (H.separation.1 _ C.g (chart_coordinate C)).1
  obtain ⟨b,hb,hb₀,hm,he⟩ := hh.self_of_nhds.2.2.2
  let w := select s ∘ C.g
  have hw : ContinuousAt w 0 := (select s).continuous.continuousAt.comp C.analytic.continuousAt
  have hu : Tendsto b (𝓝 (w 0)) (𝓝 0) := by simpa only [hb₀,w,Function.comp_apply] using hb.continuousAt.tendsto
  have hp := H.polar_leaf hb hb₀ (hm.mono fun y hy => (H.level.eq_iff _).mp hy.1)
  filter_upwards [he,C.coords,(hu.comp hw.tendsto).eventually C.coords,hw.eventually hp] with t he h₁ h₂ ht hl
  have hi : b (w t) = t := by
    have h' : C.g (b (w t)) = C.g t := he ((H.level.eq_iff _).mpr hl)
    change C.g (b (w t)) ∘ C.idx = _ at h₂
    rw [h',h₁] at h₂
    exact (add_left_cancel h₂).symm
  rwa [hi] at ht

theorem HodgeChart.supports_near : ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t → H.supports t := by
  filter_upwards [H.criterion,H.polar_near] with t ht hp hl
  exact (ht hl).2.mpr (hp hl)

theorem HodgeChart.ends_near : ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t → H.atEnds t := by
  filter_upwards [H.ends_iff,eventually_eventually_nhds.mpr H.supports_near] with t he ht hl
  exact (he hl (ht.self_of_nhds hl)).mpr ht

theorem HodgeChart.separated_near {q : ℕ} {f : Vec h → Vec q}
    (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f (source C t) i)) :
    ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t → (∀ i, IsAlgebraic ℚ (source C t i)) →
      ∃ᶠ y in 𝓝 t, BettiLevel S C W Q e V N y ∧ H.supports y ∧
        Separation.SeparatedOn (parameterClosure (f (source C 0))) (f (source C y)) := by
  filter_upwards [H.separated hf,H.supports_near,H.ends_near] with t hs hp he hl
  exact hs hl (hp hl) (he hl)

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
