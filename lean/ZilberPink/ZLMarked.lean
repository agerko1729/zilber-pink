import ZilberPink.ZLInput
import ZilberPink.ZLInside
import ZilberPink.ArithmeticComparison

/-!
# A size test at the actual reference frames

The basis size may depend on the sequence and its marking.
Only components presented on one chart by at most as many low
equations as there are coordinates need the size estimate.
-/

namespace ZilberPink.Coordinates

open Precision Filter Separation Tensor

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {Z : ℕ → Subvariety X}

def ProjectiveModel.HasLowCuts (M : ProjectiveModel X n) (L : Ultrafilter ℕ) (u : ℕ → ℕ)
    (Z : ℕ → Subvariety X) : Prop :=
  ∃ (j : Fin n) (s : Finset (Fin n)) (p : ℕ → PolyField n),
    (∀ i, LowHeight L u (fun a => p a i)) ∧
    ∀ᶠ a in (L : Filter ℕ), (∃ x ∈ (Z a : Set X), M.rep x j ≠ 0) ∧
      Z a ∈ maximalMembers (inside (M.chartCut j (s.image (p a))))

namespace Variation

variable [IrreducibleSpace X] {V : Variation M r} {A : Set X}

theorem AffineInput.optimal_lowCuts (e : V.AffineInput L u g Z)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A)
    (hz : ∀ᶠ a in (L : Filter ℕ), Z a ∈ optima V.data.e (inside A)) :
    M.HasLowCuts L u Z ∧ Subpower L (M.chartCost ∘ Z) u := by
  obtain ⟨q⟩ := e.precision hu hm
  have hx : ∀ᶠ a in (L : Filter ℕ), e.y a ∈ A := by
    filter_upwards [hz,e.base.mem] with a ha hb
    exact ha.1 hb.1
  have he : Z =ᶠ[(L : Filter ℕ)] e.B.Y := by
    filter_upwards [hz,e.B.inside_of_defined e.base hu.2 hA hx,e.B.contains,q.comparison hu] with a ha hy hl hh
    obtain ⟨c⟩ := hh
    exact eq_of_rank_estimate ha hy hl (ComparisonGerm.rank V c (M.height_lt_top (whole X)))
  refine ⟨⟨e.j,e.B.N.s,e.B.N.p,e.B.N.system.low,?_⟩,fun k => ?_⟩
  · filter_upwards [he,e.base.mem,e.B.component] with a ha hb hc
    exact ⟨⟨e.y a,hb.1,hb.2⟩,ha.symm ▸ hc⟩
  filter_upwards [he,(e.B.small e.base hu.2 hm).1 k] with a ha hb
  exact (congrArg (fun Y => M.chartCost Y ^ k) ha).le.trans hb

/-- Descent and a comparison with the actual marked reference
heights suffice. No global choice of a basis cost is needed. -/
theorem finite_of_affine_basis (V : Variation M r) (hm : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A)
    (hd : ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X))
    (hp : ∀ Z : ℕ → Subvariety X, (∀ i, Z i ∈ optima V.data.e (inside A)) →
      (∀ i, i + 2 ≤ M.chartCost (Z i)) →
      ∃ (L : Ultrafilter ℕ) (g : ℝ) (H : ℕ → Mat r),
        let b := fun i => pointBasisHeight V.weight V.label (H i)
        let u := fun i => max (M.chartCost (Z i)) (b i)
        (L : Filter ℕ) ≤ atTop ∧ 0 ≤ g ∧ (∃ e : V.AffineInput L u g Z, e.H = H) ∧
          (M.HasLowCuts L u Z → Subpower L b u)) :
    (optima V.data.e (inside A)).Finite := by
  suffices h : Comparison V.data.a sdim (inside A) (optima V.data.e (inside A)) M.chartCost by
    exact h.finite
  constructor
  · intro k
    refine (M.chartBounded_finite k).subset ?_
    exact fun Z hz => (M.chartCost_le_iff (hd _ hz.1) k).mp hz.2
  · intro Z hz
    exact ⟨Z,hz.1,hz,le_rfl,le_of_eq (add_comm _ _)⟩
  intro Z hz hb
  obtain ⟨L,g,H,hl,hg,⟨e,_⟩,hH⟩ := hp Z (fun i => (hz i).2) hb
  let b := fun i => pointBasisHeight V.weight V.label (H i)
  have hu : Tendsto (fun i => max (M.chartCost (Z i)) (b i)) (L : Filter ℕ) atTop := by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [(eventually_ge_atTop t).filter_mono hl] with i hi
    exact (hi.trans ((Nat.le_add_right i 2).trans (hb i))).trans (le_max_left _ _)
  obtain ⟨hc,hs⟩ := e.optimal_lowCuts ⟨hg,hu⟩ hm hA (.of_forall fun i => (hz i).2)
  exact ⟨L,inferInstance,hl,Z,b,.of_forall fun i => ⟨(hz i).1.1,le_rfl,le_of_eq (add_comm _ _)⟩,
    hs,fun _ => hH hc⟩

end Variation
end ZilberPink.Coordinates
