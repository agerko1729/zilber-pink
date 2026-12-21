import ZilberPink.ArithmeticBranch
import ZilberPink.BKUFieldPlot
import ZilberPink.BKUFieldSpecials
import ZilberPink.UFSubvarietyModel
import ZilberPink.PeriodExcessRows
import ZilberPink.FrameSpecialization

/-!
# The arithmetic envelope through a branch of full dimension
-/

namespace ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics

open Function Set Filter
open scoped Topology
noncomputable section

open Module
private abbrev K := ↥(algebraicClosure ℚ ℂ)

variable {B : ModelObj} (hb : B.M.StableOverAlgebraics)
    {Z : Subvariety B.X} {x : B.X} {j : Fin B.n} {d : ℕ}

include hb in
private theorem exists_center (hZ : Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X))
    (hx : x ∈ (Z : Set B.X)) (hj : B.M.rep x j ≠ 0) :
    ∃ u : B.X, B.M.rep u j ≠ 0 ∧ hb.envelope (ZilberPink.point u) = Z := by
  letI := B.M.locallyCompactSpace_points
  let A := {y | B.M.rep y j = 0}
  obtain ⟨u,hu,hn⟩ := B.M.exists_avoiding_countable Z
    ((B.M.arithmeticExceptional_countable (Z : Set B.X)).insert A) (by
      rintro D (rfl | hD)
      · exact ⟨by simpa [A] using B.M.isClosed_chart_equation j 1, fun h => hj (h hx)⟩
      exact ⟨B.M.isClosed_of_described hD.1,hD.2⟩)
  have he : hb.envelope (ZilberPink.point u) = hb.envelope Z :=
    SetLike.coe_injective (B.M.arithmeticClosure_singleton_eq hu (by
      rintro ⟨D,hD,huD⟩
      exact hn ⟨D,Or.inr hD,huD⟩))
  exact ⟨u,fun h => hn ⟨A,Or.inl rfl,h⟩,he.trans ((hb.envelope_eq_iff Z).mpr hZ)⟩

include hb in
/-- On an arithmetic subvariety of dimension at most d, every choice of
d+1 affine coordinates satisfies a nontrivial arithmetic equation. -/
theorem projection_equation (hZ : Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X))
    (hx : x ∈ (Z : Set B.X)) (hj : B.M.rep x j ≠ 0) (hd : sdim Z ≤ (d : ℤ))
    (π : Fin (d+1) → Fin B.n) :
    ∃ p : MvPolynomial (Fin (d+1)) K, p ≠ 0 ∧
      ∀ y ∈ (Z : Set B.X), B.M.rep y j ≠ 0 → Specialization.value (B.M.chart j y ∘ π) p = 0 := by
  obtain ⟨u,hu,he⟩ := hb.exists_center hZ hx hj
  obtain ⟨k,C,L,_,_,hl⟩ := hb.exists_fieldPlot hu
  have hj' : B.M.rep (L.g 0) j ≠ 0 := L.center.symm ▸ hu
  let w := B.M.chart j u
  have hn : ¬ AlgebraicIndependent ℚ (w ∘ π) := by
    intro hi
    let H := (fderiv ℂ C.g 0).toLinearMap
    let P := (PeriodExcess.select π).toLinearMap.comp H.range.subtype
    have hp : Surjective P := by
      intro v
      obtain ⟨δ,hδ⟩ := ArithmeticDerivation.independent_surjective hi v
      have ht : ArithmeticDerivation.evaluate w δ ∈ H.range := by
        rw [show H.range = _ from C.tangent_range]
        exact ArithmeticDerivation.lies_in_tangent w δ
      exact ⟨⟨_,ht⟩,hδ⟩
    have hh := LinearMap.finrank_le_finrank_of_surjective hp
    rw [finrank_pi,Fintype.card_fin] at hh
    have hk := B.M.plot_rank_le_sdim _ L.plot hj' L.lands
    rw [hl.fderiv_eq,he] at hk
    change (finrank ℂ H.range : ℤ) ≤ sdim Z at hk
    omega
  have hn' : ¬ Injective (Specialization.value (w ∘ π)) := fun hi =>
    hn (AlgebraicIndependent.restrictScalars (algebraMap ℚ K).injective (algebraicIndependent_iff_injective_aeval.mpr hi))
  unfold Function.Injective at hn'
  push Not at hn'
  obtain ⟨p,q,hpq,hne⟩ := hn'
  refine ⟨p-q,sub_ne_zero.mpr hne,fun y hy hyj => ?_⟩
  rw [← he] at hy
  have hs := (B.M.mem_arithmeticClosure_iff_chart hu hyj).mp hy
  apply Fuchsian.Infinitesimal.Equations.specializes_proj π hs (p-q)
  exact (map_sub (Specialization.value (w ∘ π)) p q).trans (sub_eq_zero.mpr hpq)

include hb in
/-- A full-dimensional smooth branch captures the entire local arithmetic
envelope of its center, even at a crossing of several analytic branches. -/
theorem near_of_branch {g : Vec d → B.X} {P : B.X → Prop}
    (hg : B.M.Plot g) (hj : B.M.rep (g 0) j ≠ 0)
    (hi : Function.Injective (fderiv ℂ (B.M.chart j ∘ g) 0))
    (hZ : Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X))
    (hd : sdim Z ≤ (d : ℤ)) (hl : ∀ᶠ t in 𝓝 0, g t ∈ (Z : Set B.X))
    (hp : ∀ᶠ t in 𝓝 0, P (g t)) :
    B.M.Near (g 0) fun y => y ∈ B.M.arithmeticClosure {g 0} → P y := by
  have hc : ∀ᶠ t in 𝓝 0, B.M.rep (g t) j ≠ 0 :=
    hg.eventually_of_near ⟨j,hj,univ,univ_mem,fun _ h _ => h⟩
  have hh := ArithmeticBranch.near_specializes (hg.analytic_chart hj) hi (fun π => by
    obtain ⟨p,hn,he⟩ := hb.projection_equation hZ hl.self_of_nhds hj hd π
    exact ⟨p,hn,(hl.and hc).mono (fun t h => he _ h.1 h.2)⟩) (hc.and hp)
  refine ⟨j,hj,_,hh,fun y hy hw hm => ?_⟩
  obtain ⟨t,⟨ht,hP⟩,he⟩ := hw ((B.M.mem_arithmeticClosure_iff_chart hj hy).mp hm)
  exact eq_of_chart_eq ht hy he ▸ hP

end
end ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics
