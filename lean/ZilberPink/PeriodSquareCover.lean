import ZilberPink.PeriodSquareGerm

/-!
# Countable algebraic covers of a connected graph germ
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

namespace PeriodSquare

open MvPolynomial
namespace Graph

variable (G : Graph)

theorem covered {I : Type} [Countable I] (Z : I → Set Plane) (hc : ∀ i, IsClosed (Z i))
    (h : ∀ᶠ t in 𝓝 0, ∃ i, G.pt t ∈ Z i) : ∃ i, G.hull ⊆ Z i := by
  classical
  by_contra! hn
  have hh (i : I) : ∃ q : Poly, Z i ⊆ zeros q ∧ ¬ G.Vanishes q := by
    obtain ⟨x,hx,hm⟩ := not_subset.mp (hn i)
    obtain ⟨q,hq,he⟩ := separate (hc i) hm
    exact ⟨q,hq,fun ht => he (hx q ht)⟩
  choose p hp he using hh
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp (G.analytic_values.eventually_analyticAt.and (G.coord_pt.and h))
  let W := Metric.ball (0:ℂ) r
  let f := fun i t => eval (G.values t) (p i)
  have hF (i : I) : AnalyticOnNhd ℂ (f i) W := fun t hw =>
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (ht hw).1) (p i)
  have ho : IsOpen W := Metric.isOpen_ball
  letI : BaireSpace W := ho.baireSpace
  letI : Nonempty W := ⟨⟨0,Metric.mem_ball_self hr⟩⟩
  let S := fun i => {t : W | f i t = 0}
  have hS (i : I) : IsClosed (S i) := isClosed_eq (continuousOn_iff_continuous_restrict.mp (hF i).continuousOn) continuous_const
  have hu : ⋃ i, S i = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨_,hy,i,hi⟩ := ht t.2
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    change eval (G.values t.val) (p i) = 0
    rw [← hy]
    exact hp i hi
  obtain ⟨i,a,ha⟩ := nonempty_interior_of_iUnion_of_closed hS hu
  have hb : ∀ᶠ t in 𝓝 a.val, f i t = 0 := by
    rw [← ho.nhdsWithin_eq a.2,← eventually_nhds_subtype_iff W a]
    exact mem_interior_iff_mem_nhds.mp ha
  have hz := (hF i).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected a.2 hb
  exact he i ((ho.eventually_mem (Metric.mem_ball_self hr)).mono fun _ hy => hz hy)

theorem subset_closed {C : Set Plane} (hc : IsClosed C) (h : ∀ᶠ t in 𝓝 0, G.pt t ∈ C) : G.hull ⊆ C :=
  (G.covered (fun _ : Unit => C) (fun _ => hc) (h.mono fun _ ht => ⟨(),ht⟩)).choose_spec

def variety : Subvariety Plane := by
  refine ⟨G.hull,⟨⟨G.center,G.mem_hull⟩,?_⟩,G.closed_hull⟩
  apply isPreirreducible_iff_isClosed_union_isClosed.mpr
  intro U V hu hv h
  let Z := fun i : Bool => if i then U else V
  have hc : ∀ i, IsClosed (Z i) := by rintro (_ | _) <;> assumption
  obtain ⟨i,hi⟩ := G.covered Z hc (G.lands.mono fun t ht =>
    (h ht).elim (fun hx => ⟨true,hx⟩) (fun hx => ⟨false,hx⟩))
  cases i
  · exact Or.inr hi
  · exact Or.inl hi

end Graph

end PeriodSquare
end
end ZilberPink.Legendre
