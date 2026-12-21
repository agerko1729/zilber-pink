import ZilberPink.BKUSupportStationary
import ZilberPink.SpinInnerAgrees

/-!
# Simultaneous avoidance of isolated stationary points

A change of marking at any nearby point conjugates the
projector by a rational matrix. In one fixed marking
there are only countably many such projectors and each
has only countably many isolated stationary points.
-/

namespace ZilberPink.Fuchsian.Realization

open Coordinates AffineLine PlaneVariation SpinSquare Set Function Filter TopologicalSpace
open scoped Topology
noncomputable section

private theorem countable_isolated (S : Set ℂ) :
    {t ∈ S | ∀ᶠ z in 𝓝[≠] t, z ∉ S}.Countable := by
  let C := {t ∈ S | ∀ᶠ z in 𝓝[≠] t, z ∉ S}
  letI : DiscreteTopology C := by
    refine discreteTopology_subtype_iff'.mpr fun t ht => ?_
    obtain ⟨O,hs,ho,ht'⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp ht.2)
    refine ⟨O,ho,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨ht',ht⟩)⟩
    rintro z ⟨hz,hc⟩
    by_contra he
    exact hs hz he hc.1
  exact separableSpace_iff_countable.mp (inferInstance : SeparableSpace C)

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r} (R : Realization V A)

def RegularVelocity (t : ℂ) : Prop :=
  ∀ E : Mat r, (∀ σ : ℂ ≃+* ℂ, E.map σ = E) →
    (∀ᶠ s in 𝓝[≠] t, R.projected (line P t) E s ∉ parabolicSpace V.label 1) →
    R.projected (line P t) E t ∉ parabolicSpace V.label 1

private theorem rational_remark {i j : Space P} {x : ℂ} (hx : x ∉ P)
    (hi : ∀ᶠ s in 𝓝 x, Agrees R i s) (hj : ∀ᶠ s in 𝓝 x, Agrees R j s)
    (E : Mat r) (hE : ∀ σ : ℂ ≃+* ℂ, E.map σ = E) :
    ∃ F : Matrix (Fin r) (Fin r) ℚ, R.projected j E =ᶠ[𝓝 x] R.projected i (F.map (algebraMap ℚ ℂ)) := by
  obtain ⟨e,_,he⟩ := remark_of_agrees R hx hi hj
  let G := e.v * E * e.l
  have hr (σ : ℂ ≃+* ℂ) : G.map σ = G := by
    simp only [G,Matrix.map_mul,hE,e.map_l_aut,show e.v.map σ = e.v from e.reverse.map_l_aut σ]
  have hh (u v) : ∃ q : ℚ, (q : ℂ) = G u v :=
    rational_of_fixed (fun σ => congrFun (congrFun (hr σ) u) v)
  choose F hF using hh
  refine ⟨Matrix.of F,?_⟩
  rw [show (Matrix.of F).map (algebraMap ℚ ℂ) = G from Matrix.ext hF]
  filter_upwards [he] with t ht
  have hl : R.conjugation j E t = R.conjugation i G t := by
    simp only [conjugation,ht,Matrix.mul_inv_rev,Matrix.inv_eq_right_inv e.vl,G,mul_assoc]
  unfold projected
  rw [hl]

theorem frequently_regularVelocity (i : Space P) : ∃ᶠ t in 𝓝 (coord i), R.RegularVelocity t := by
  letI : Countable (Matrix (Fin r) (Fin r) ℚ) := inferInstanceAs (Countable (Fin r → Fin r → ℚ))
  let D := fun F : Matrix (Fin r) (Fin r) ℚ =>
    {t | R.projected i (F.map (algebraMap ℚ ℂ)) t ∈ parabolicSpace V.label 1}
  let S := ⋃ F, {t ∈ D F | ∀ᶠ z in 𝓝[≠] t, z ∉ D F}
  have hs : S.Countable := countable_iUnion fun F => countable_isolated (D F)
  have h := (mem_closure_iff_frequently.mp (hs.dense_compl ℂ (coord i))).and_eventually
    ((P.finite_toSet.isClosed.isOpen_compl.eventually_mem (coord_notMem i)).and
      (eventually_eventually_nhds.mpr (agrees_near R i)))
  refine h.mono ?_
  rintro t ⟨hn,ht,hi⟩ E hE hh he
  have hj := agrees_near R (line P t)
  rw [coord_line ht] at hj
  obtain ⟨F,hF⟩ := R.rational_remark ht hi hj E hE
  apply hn
  refine mem_iUnion_of_mem F ⟨?_,?_⟩
  · change R.projected i _ t ∈ parabolicSpace V.label 1
    rwa [←hF.self_of_nhds]
  filter_upwards [hF.filter_mono nhdsWithin_le_nhds,hh] with z hz hz'
  change R.projected i _ z ∉ parabolicSpace V.label 1
  rwa [←hz]

end
end ZilberPink.Fuchsian.Realization
