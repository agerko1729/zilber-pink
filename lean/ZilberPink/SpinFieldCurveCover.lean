import ZilberPink.SpinCrossGraph

/-!
# A holomorphic germ covered by countably many algebraic curves lies in one of them
-/

namespace ZilberPink.Fuchsian.SpinSquare.PointField

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation
variable {P Q : Finset ℂ} {V : Variation (model P) 3} {W : Variation (model Q) 3}
    {i : Space P} {k : Space Q} {A A' : ℂ → Mat 3} {C : Realization V A} {C' : Realization W A'}
    {j l : Fin 3} {s t x y : ℂ} {R : RationalChange 3}

open Infinitesimal
variable {δ : ArithmeticDerivation} {B B' : ℂ → Mat 3}

open Plane MvPolynomial

theorem germ_cover {S : Set (Subvariety (Pair P Q))} {g : ℂ → Pair P Q} (hc : S.Countable)
    (hg : AnalyticAt ℂ (coords ∘ g) x) (he : ∀ᶠ t in 𝓝 x, g t ∈ locus S) :
    ∃ Z ∈ S, ∀ᶠ t in 𝓝 x, g t ∈ (Z : Set (Pair P Q)) := by
  classical
  letI : Countable S := hc.to_subtype
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp (hg.eventually_analyticAt.and he)
  let U := Metric.ball x r
  have ho : IsOpen U := Metric.isOpen_ball
  letI : BaireSpace U := ho.baireSpace
  letI : Nonempty U := ⟨⟨x,Metric.mem_ball_self hr⟩⟩
  by_contra hn
  have hs (i : S) : ∃ q : Poly, (i.val : Set (Pair P Q)) ⊆ zeros q ∧ ∃ t ∈ U, g t ∉ zeros q := by
    have hm : ∃ t ∈ U, g t ∉ (i.val : Set (Pair P Q)) := by
      by_contra! h
      exact hn ⟨i.val,i.property,(ho.eventually_mem (Metric.mem_ball_self hr)).mono h⟩
    obtain ⟨t,hu,h⟩ := hm
    obtain ⟨q,hq,hq'⟩ := separate i.val.isClosed h
    exact ⟨q,hq,t,hu,hq'⟩
  choose p hp hk using hs
  let f := fun i t => eval (coords (g t)) (p i)
  have hF (i : S) : AnalyticOnNhd ℂ (f i) U := fun t hw =>
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (ht hw).1) (p i)
  let T := fun i => {t : U | f i t = 0}
  have hS (i : S) : IsClosed (T i) :=
    isClosed_eq (continuousOn_iff_continuous_restrict.mp (hF i).continuousOn) continuous_const
  have hu : ⋃ i, T i = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨Z,hZ,hz⟩ := mem_iUnion₂.mp (ht t.2).2
    exact mem_iUnion.mpr ⟨⟨Z,hZ⟩,hp ⟨Z,hZ⟩ hz⟩
  obtain ⟨i,a,ha⟩ := nonempty_interior_of_iUnion_of_closed hS hu
  have hb : ∀ᶠ t in 𝓝 a.val, f i t = 0 := by
    rw [← ho.nhdsWithin_eq a.2,← eventually_nhds_subtype_iff U a]
    exact mem_interior_iff_mem_nhds.mp ha
  have hz := (hF i).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected a.2 hb
  obtain ⟨t,hu,hn⟩ := hk i
  exact hn (hz hu)

end
end ZilberPink.Fuchsian.SpinSquare.PointField
