import ZilberPink.PeriodSquareCover

/-!
# A polynomial equation from countably many proper subvarieties
-/

namespace ZilberPink.Fuchsian.SpinSquare.Plane

open Set Filter Coordinates AffineLine MvPolynomial
open scoped Topology
noncomputable section

abbrev Pair (P Q : Finset ℂ) := (model P).Product (model Q)
abbrev M (P Q : Finset ℂ) := (model P).segre (model Q)
abbrev Poly := MvPolynomial (Fin 2) ℂ

variable {P Q : Finset ℂ}

def coords (x : Pair P Q) : Vec 2 := ![coord x.fst,coord x.snd]

private def u (k : Fin (2*2)) : Poly :=
  ![1,X 0] (finProdFinEquiv.symm k).1 * ![1,X 1] (finProdFinEquiv.symm k).2

theorem polynomial_rep (p : MvPolynomial (Fin (2*2)) ℂ) :
    ∃ q : Poly, ∀ x : Pair P Q, eval (coords x) q = eval ((M P Q).rep x) p := by
  refine ⟨bind₁ u p,fun x => ?_⟩
  change aeval (coords x) (bind₁ u p) = aeval ((M P Q).rep x) p
  rw [aeval_bind₁]
  have he : (fun i => aeval (coords x) (u i)) = (M P Q).rep x := by
    apply Segre.ext
    intro i j
    rw [(model P).segre_rep_index (model Q)]
    simp only [u,Segre.index,Equiv.symm_apply_apply,map_mul]
    fin_cases i <;> fin_cases j <;> simp [model,coords]
  rw [he]

def zeros (p : Poly) : Set (Pair P Q) := {x | eval (coords x) p = 0}

theorem separate {C : Set (Pair P Q)} (h : IsClosed C) {x : Pair P Q} (hx : x ∉ C) :
    ∃ p : Poly, C ⊆ zeros p ∧ x ∉ zeros p := by
  obtain ⟨_,⟨⟨T,rfl⟩,_⟩,rfl⟩ := ((M P Q).closed_iff C).mp h
  change ¬ ∀ p ∈ T, eval ((M P Q).rep x) p = 0 at hx
  push Not at hx
  obtain ⟨p,hp,he⟩ := hx
  obtain ⟨q,hq⟩ := polynomial_rep p
  exact ⟨q,fun y hy => (hq y).trans (hy p hp),fun hh => he ((hq x).symm.trans hh)⟩

theorem equation {S : Set (Subvariety (Pair P Q))} (hc : S.Countable)
    (hn : whole (Pair P Q) ∉ S) {x : ℂ} {g : ℂ → ℂ} (ha : AnalyticAt ℂ g 0)
    (h : ∀ᶠ t in 𝓝 0, ∃ z ∈ locus S, coords z = ![x+t,g t]) :
    ∃ p : Poly, p ≠ 0 ∧ ∀ᶠ t in 𝓝 0, eval ![x+t,g t] p = 0 := by
  classical
  letI : Countable S := hc.to_subtype
  have hh (i : S) : ∃ q : Poly, q ≠ 0 ∧ (i.val : Set (Pair P Q)) ⊆ zeros q := by
    obtain ⟨y,hy⟩ : ∃ y, y ∉ (i.val : Set (Pair P Q)) := by
      by_contra! he
      have hi : i.val = whole (Pair P Q) := SetLike.ext' (eq_univ_of_forall he)
      exact hn (hi ▸ i.property)
    obtain ⟨q,hq,hne⟩ := separate i.val.isClosed hy
    exact ⟨q,fun h₀ => hne (by simp [zeros,h₀]),hq⟩
  choose p hp he using hh
  let values := fun t => ![x+t,g t]
  have hv : AnalyticAt ℂ values 0 := Legendre.PlaneGraph.analytic_point ha
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp (hv.eventually_analyticAt.and h)
  let W := Metric.ball (0:ℂ) r
  let f := fun i t => eval (values t) (p i)
  have hF (i : S) : AnalyticOnNhd ℂ (f i) W := fun t hw =>
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (ht hw).1) (p i)
  have ho : IsOpen W := Metric.isOpen_ball
  letI : BaireSpace W := ho.baireSpace
  letI : Nonempty W := ⟨⟨0,Metric.mem_ball_self hr⟩⟩
  let T := fun i => {t : W | f i t = 0}
  have hS (i : S) : IsClosed (T i) := isClosed_eq (continuousOn_iff_continuous_restrict.mp (hF i).continuousOn) continuous_const
  have hu : ⋃ i, T i = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨_,z,hz,hv⟩ := ht t.2
    obtain ⟨C,hC,hy⟩ := mem_iUnion₂.mp hz
    let i : S := ⟨C,hC⟩
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    change eval ![x+t.val,g t.val] (p i) = 0
    rw [←hv]
    exact he i hy
  obtain ⟨i,a,ha⟩ := nonempty_interior_of_iUnion_of_closed hS hu
  have hb : ∀ᶠ t in 𝓝 a.val, f i t = 0 := by
    rw [← ho.nhdsWithin_eq a.2,← eventually_nhds_subtype_iff W a]
    exact mem_interior_iff_mem_nhds.mp ha
  have hz := (hF i).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected a.2 hb
  exact ⟨p i,hp i,(ho.eventually_mem (Metric.mem_ball_self hr)).mono fun _ hy => hz hy⟩

end
end ZilberPink.Fuchsian.SpinSquare.Plane
