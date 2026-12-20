import ZilberPink.HeckeDegreeHeight
import ZilberPink.PeriodFactorCollisions

/-!
# Polynomial height on full-dimensional elliptic patterns

If a non-CM parameter is fixed, use it as the representative
of its period class. The finite-fiber projection to the independent
parameters then has a constant slot and cannot be dominant.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Set Coordinates AffineLine Factors
noncomputable section

variable {I : Type} [Finite I] {S D : ModelObj} {hS : S.M.StableOverAlgebraics}
    {f : I → S.X → Space twice} {W : WeightedVariation S.M 1}

private theorem representatives_through (u : I → ℂ) {i : I} (hi : u i ∉ exceptional) :
    ∃ (v : Fin (parameterClasses u).ncard → I) (j : Fin (parameterClasses u).ncard),
      v j = i ∧ ∀ k, u k ∉ exceptional → ∃ l, PeriodMatch (u (v l)) (u k) := by
  classical
  obtain ⟨v,hv⟩ := exists_representatives u
  obtain ⟨j,hj⟩ := hv i hi
  refine ⟨Function.update v j i,j,Function.update_self ..,fun k hk => ?_⟩
  obtain ⟨l,hl⟩ := hv k hk
  refine ⟨l,?_⟩
  by_cases he : l = j
  · subst l
    rw [Function.update_self]
    exact Related.trans (Related.symm hj) hl
  rwa [Function.update_of_ne he]

theorem dim_lt_of_frozen_nonCM {g : S.X → D.X} (hg : S.M.RegularInCharts D.M g)
    (hr : ∀ i, S.M.RegularInCharts line.M (f i)) (hi : Function.Injective (fun x => (g x,values f x)))
    {Y : Subvariety S.X} {x : S.X} (hx : x ∈ (Y : Set S.X))
    (hp : Pattern f Y (values f x)) {i : I} (hf : Frozen f Y i) (hn : values f x i ∉ exceptional) :
    sdim Y < sdim (whole D.X) + (parameterClasses (values f x)).ncard := by
  obtain ⟨v,j,hj,hv⟩ := representatives_through (values f x) hn
  let k := (parameterClasses (values f x)).ncard
  let F := S.powerMap D line g (f ∘ v)
  have hF : S.M.RegularInCharts (D.power line k).M F :=
    S.regular_powerMap D line hg (fun l => hr (v l))
  have hd := hF.dimension_of_finite_fiberIn Y (hp.finite_fiber hi hv)
  let A := {w | D.slot line k j w = f i x}
  have hA : IsClosed A := (D.slot_regular line k j).isClosed_equalizer
    ((D.power line k).M.regular_const line.M (f i x))
  have hsub : (hF.imageClosure Y : Set (D.power line k).X) ⊆ A := by
    apply closure_minimal _ hA
    rintro _ ⟨y,hy,rfl⟩
    change D.slot line k j (F y) = f i x
    rw [show D.slot line k j (F y) = f (v j) y from S.slot_powerMap D line g (f ∘ v) j y,hj]
    exact coord_injective (hf _ hy _ hx)
  have hn' : hF.imageClosure Y ≠ whole (D.power line k).X := by
    intro he
    rw [he] at hsub
    have h (b : Space twice) : b = f i x := by
      let a : Fin k → S.X → Space twice := fun _ _ => b
      exact (S.slot_powerMap D line g a j x).symm.trans (hsub (mem_univ _))
    have hh := congrArg coord ((h (of 2 (by simp [twice]))).trans (h (of 3 (by simp [twice]))).symm)
    norm_num at hh
  have hlt := sdim_strictMono (D.power line k).smooth.1 (lt_of_le_of_ne (le_whole _) hn')
  rw [hd,D.dim_power,show sdim (whole line.X) = 1 from sdim_whole twice,mul_one] at hlt
  exact hlt

theorem Presentation.full_pattern_height (P : Presentation W (values f)) (h : ArithmeticParameters hS f)
    {g : S.X → D.X} (hg : S.M.RegularInCharts D.M g) (hi : Function.Injective (fun x => (g x,values f x))) :
    ∃ N : ℕ, ∀ {Y : Subvariety S.X}, Chow.DefinedOverAlgebraics S.M.chow (Y : Set S.X) →
      sdim (whole D.X) + W.V.data.a Y ≤ sdim Y → W.V.intrinsicHeight Y ≤ (2+S.M.chartCost Y)^N := by
  obtain ⟨N,hN⟩ := P.height_of_frozen S.smooth h
  refine ⟨N,fun {Y} hY hd => hN hY le_rfl (fun i _ hf _ x hx hn => ?_)⟩
  let A : Parameters W (values f) := ⟨P.1,fun x => (P.2.choose_spec.2 x).choose⟩
  obtain ⟨z,hz,hp,he⟩ := A.domain_pattern h.regular Y
  have hh := dim_lt_of_frozen_nonCM hg h.regular hi hz hp hf ((hf _ hz _ hx).symm ▸ hn)
  rw [← he] at hh
  exact (hh.not_ge hd).elim

theorem Presentation.special_height (P : Presentation W (values f)) (h : ArithmeticParameters hS f)
    {g : S.X → D.X} (hg : S.M.RegularInCharts D.M g) (hi : Function.Injective (fun x => (g x,values f x)))
    (hd : sdim (whole S.X) = sdim (whole D.X) + Nat.card I) :
    ∃ N : ℕ, ∀ Y ∈ W.V.data.special, W.V.intrinsicHeight Y ≤ (2+S.M.chartCost Y)^N := by
  let A : Parameters W (values f) := ⟨P.1,fun x => (P.2.choose_spec.2 x).choose⟩
  obtain ⟨N,hN⟩ := P.full_pattern_height h hg hi
  refine ⟨N,fun Y hy => hN ?_ ((A.special_iff_dimension hg h.regular hi hd Y).mp hy).ge⟩
  exact A.special_defined hS (fun σ x => funext fun i => h.equivariant i σ x) S.smooth hy

end
end ZilberPink.Legendre.IsogenyHeight
