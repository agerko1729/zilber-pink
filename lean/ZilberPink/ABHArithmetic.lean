import ZilberPink.ABHClosed
import ZilberPink.AAWInputs
import ZilberPink.AAWLocal

/-!
# Precision estimates for arithmetic competitors only

The low component is itself arithmetic. Consequently
optimality among arithmetic subvarieties already forces
equality with that component.
-/

namespace ZilberPink.Coordinates.Variation

open Filter

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {A : Set X} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {Z : ℕ → Subvariety X}

theorem AffineInput.arithmetic_optimal_lowCuts (e : V.AffineInput I u g Z)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) (hm : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A)
    (hz : ∀ᶠ a in (I : Filter ℕ), Z a ∈ optima V.data.e (M.arithmeticInside A)) :
    M.HasLowCuts I u Z ∧ Subpower I (M.chartCost ∘ Z) u := by
  obtain ⟨q⟩ := e.precision hu hm
  have hx : ∀ᶠ a in (I : Filter ℕ), e.y a ∈ A := by
    filter_upwards [hz,e.base.mem] with a ha hb
    exact ha.1.1 hb.1
  obtain ⟨hc,hd⟩ := e.B.small e.base hu.2 hm
  have he : Z =ᶠ[(I : Filter ℕ)] e.B.Y := by
    filter_upwards [hz,e.B.inside_of_defined e.base hu.2 hA hx,hd,e.B.contains,q.comparison hu] with a ha hy hd hl hh
    obtain ⟨c⟩ := hh
    exact eq_of_rank_estimate ha ⟨hy,hd⟩ hl (ComparisonGerm.rank V c (M.height_lt_top (whole X)))
  refine ⟨⟨e.j,e.B.N.s,e.B.N.p,e.B.N.system.low,?_⟩,fun k => ?_⟩
  · filter_upwards [he,e.base.mem,e.B.component] with a ha hb hc
    exact ⟨⟨e.y a,hb.1,hb.2⟩,ha.symm ▸ hc⟩
  filter_upwards [he,hc k] with a ha hb
  exact (congrArg (fun Y => M.chartCost Y ^ k) ha).le.trans hb

theorem arithmetic_finite_of_affine (V : Variation M r) (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A) (he : V.HasIntrinsicEstimate A)
    (hp : ∀ Z : ℕ → Subvariety X, (∀ i, Z i ∈ optima V.data.e (M.arithmeticInside A)) →
      (∀ i, i + 2 ≤ M.chartCost (Z i)) → ∃ (I : Ultrafilter ℕ) (g : ℝ), (I : Filter ℕ) ≤ atTop ∧
        0 ≤ g ∧ Nonempty (V.AffineInput I (V.intrinsicScale ∘ Z) g Z)) :
    (optima V.data.e (M.arithmeticInside A)).Finite := by
  classical
  by_contra hn
  have h (i : ℕ) : ∃ Z ∈ optima V.data.e (M.arithmeticInside A), i + 2 ≤ M.chartCost Z := by
    by_contra! ht
    apply hn
    exact (M.chartBounded_finite (i + 2)).subset
      (fun Z hZ => (M.chartCost_le_iff hZ.1.2 _).mp (ht Z hZ).le)
  choose Z hz hc using h
  obtain ⟨I,g,hI,hg,⟨e⟩⟩ := hp Z hz hc
  have hu := V.tendsto_intrinsicScale hI hc
  obtain ⟨ht,hl⟩ := e.arithmetic_optimal_lowCuts ⟨hg,hu⟩ hM hA (.of_forall hz)
  exact V.not_subpower_intrinsicHeight hl (he I _ Z hI hu (fun i => (hz i).1) ht hl)

end ZilberPink.Coordinates.Variation
