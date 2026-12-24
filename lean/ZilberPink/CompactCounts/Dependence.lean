import ZilberPink.PeriodBounds.Arcs

/-! # Arithmetic directions on a sample satisfying polynomial identities -/

namespace ZilberPink.Coordinates.HorizontalDimension
open ArithmeticDerivation Set Filter Module IncidenceCount MvPolynomial
open private base_bound from ZilberPink.PointBounds.Incidence

noncomputable section

theorem DimAtMost.exists_constants {I : Type} {l : Filter I} {n q : ℕ} {v : I → Vec n}
    (hv : DimAtMost l v q) :
    ∃ A : Set ℂ, A.Finite ∧ ∀ᶠ t in l, finrank ℂ (directions A (v t)) ≤ q := by
  classical
  obtain ⟨U, hU, b, hb⟩ := hv
  let J := {s : Finset (Fin n) // q < s.card}
  choose p hp hd hv he using fun s : J => hb s.val s.property
  let A := Finset.univ.biUnion fun s : J => (p s).coeffs
  refine ⟨A, Finset.finite_toSet A, ?_⟩
  filter_upwards [hU] with t ht
  apply base_bound
  intro s hs
  let j : J := ⟨s,hs⟩
  exact ⟨p j, hp j, hv j, fun _ h => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩, he j ⟨t,ht⟩⟩

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## From field derivatives to algebraic dependence on a germ

Adjoin the finitely many fixed constants as extra coordinates. If field
derivatives fail to span the remaining directions, a polynomial over
the algebraic numbers vanishes at this tuple and stays nonzero after
specializing the constants. Baire's theorem gives one such equation
on a whole ball of analytic parameters.
-/

namespace ZilberPink.ArithmeticDerivation

open MvPolynomial Coordinates Specialization Set
open private specialize evaluate_specialize from ZilberPink.PointBounds.Incidence
noncomputable section

variable {I : Type} [Fintype I]

/-- A single countable list of polynomials detects rank deficiency at any
point for the given finite set of constants. -/
theorem equations_of_deficient (A : Set ℂ) (hA : A.Finite) :
    ∃ S : Set (MvPolynomial I ℂ), S.Countable ∧
      ∀ x : I → ℂ, directions A x ≠ ⊤ → ∃ p ∈ S, p ≠ 0 ∧ eval x p = 0 := by
  classical
  letI := hA.fintype
  let n := Fintype.card (A ⊕ I)
  let e := Fintype.equivFin (A ⊕ I)
  let a : Vec n := Sum.elim Subtype.val (fun _ => 0) ∘ e.symm
  let L : (I → ℂ) →L[ℂ] Vec n := ContinuousLinearMap.pi fun j =>
    Sum.elim (fun _ : A => 0) (fun i => ContinuousLinearMap.proj i) (e.symm j)
  let T := fun x => a + L x
  have he (x) : T x = Sum.elim Subtype.val x ∘ e.symm := by
    funext j
    cases h : e.symm j <;> simp [T, a, L, h]
  let K := algebraicClosure ℚ ℂ
  let P := MvPolynomial (Fin n) K
  haveI : Countable P := GaugeDescent.countable_equations
  let R (p : P) : MvPolynomial I ℂ :=
    specialize Subtype.val (rename e.symm (MvPolynomial.map (algebraMap K ℂ) p))
  have hR (p : P) (x) : eval x (R p) = eval (T x) (MvPolynomial.map (algebraMap K ℂ) p) := by
    simp only [R, evaluate_specialize, eval_rename, he]
  refine ⟨range R, countable_range R, fun x hx => ?_⟩
  by_contra hn
  apply hx
  apply top_unique
  intro v _
  have hm : L v ∈ relationTangent (T x) := by
    apply (mem_relationTangent _ _).mpr
    intro q hq hz
    obtain ⟨p, rfl⟩ := Chow.exists_algebraic_lift hq
    have hp : R p = 0 := by
      by_contra h
      exact hn ⟨R p, mem_range_self p, h, (hR p x).trans hz⟩
    let g := fun u => eval u (MvPolynomial.map (algebraMap K ℂ) p)
    have hzero : g ∘ T = 0 := funext fun y => (hR p y).symm.trans (by rw [hp, map_zero, Pi.zero_apply])
    have hg : DifferentiableAt ℂ g (T x) :=
      (AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _).differentiableAt
    have ht : HasFDerivAt T L x := L.hasFDerivAt.const_add a
    have hd := (hg.hasFDerivAt.comp x ht).fderiv
    rw [hzero, fderiv_zero] at hd
    exact (DFunLike.congr_fun hd v).symm
  rw [← range_evaluate] at hm
  obtain ⟨δ, hδ⟩ := hm
  have hd (j : A ⊕ I) : δ (T x (e j)) = L v (e j) := congrFun hδ (e j)
  refine ⟨δ, fun z hz => ?_, funext fun i => ?_⟩
  · simpa [T, L, a] using hd (.inl ⟨z,hz⟩)
  change δ (x i) = v i
  simpa [T, L, a] using hd (.inr i)

end
end ZilberPink.ArithmeticDerivation

namespace ZilberPink.Coordinates.HorizontalDimension

open MvPolynomial ArithmeticDerivation Set Filter Module
open scoped Topology
noncomputable section

variable {e n p : ℕ} {A : Set ℂ}

private theorem relation_on_ball {I : Type} [Fintype I] {f : Vec e → I → ℂ}
    {U : Set (Vec e)} (ho : IsOpen U) (hc : IsConnected U) (hf : AnalyticOnNhd ℂ f U)
    (hA : A.Finite) (hr : ∀ t ∈ U, directions A (f t) ≠ ⊤) :
    ∃ q : MvPolynomial I ℂ, q ≠ 0 ∧ ∀ t ∈ U, eval (f t) q = 0 := by
  obtain ⟨S, hS, h⟩ := equations_of_deficient (I := I) A hA
  haveI : Countable S := hS.to_subtype
  haveI : Nonempty U := hc.nonempty.to_subtype
  let F (q : S) (_ : Unit) (t : Vec e) := eval (f t) q.val
  have ha (q : S) (z : Unit) : AnalyticOnNhd ℝ (F q z) U := by
    intro t ht
    have hv : AnalyticAt ℂ (F q z) t := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (hf t ht)) q.val
    exact hv.restrictScalars
  obtain ⟨t, ht⟩ := (dense_common_vanishing ho hc.isPreconnected F ha).nonempty
  obtain ⟨q, hq, hn, hz⟩ := h (f t.val) (hr t.val t.property)
  exact ⟨q, hn, fun s hs => ht ⟨q, hq⟩ (fun _ => hz) s hs ()⟩

/-- A pointwise bound for the field derivatives fixing a common finite
set of complex constants bounds the algebraic dimension of the germ. -/
theorem DimAtMost.of_directions {f : Vec e → Vec n}
    (hf : AnalyticAt ℂ f 0) (hA : A.Finite)
    (hr : ∀ᶠ t in 𝓝 0, finrank ℂ (directions A (f t)) ≤ p) :
    DimAtMost (𝓝 0) f p := by
  classical
  obtain ⟨R, hR, hb⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and hr)
  let U := Metric.ball (0 : Vec e) R
  have hc : IsConnected U := ⟨⟨0, Metric.mem_ball_self hR⟩, (convex_ball _ _).isPreconnected⟩
  have he (J : Finset (Fin n)) (hJ : p < J.card) :
      ∃ q : MvPolynomial (Fin n) ℂ, q ≠ 0 ∧ q.vars ⊆ J ∧ ∀ t ∈ U, eval (f t) q = 0 := by
    let j : J → Fin n := Subtype.val
    let g := fun t => f t ∘ j
    have hg : AnalyticOnNhd ℂ g U := fun t ht =>
      analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp (hb ht).1 (j i)
    have hd (t) (ht : t ∈ U) : directions A (g t) ≠ ⊤ := by
      intro h
      have hk := (Submodule.finrank_map_le (selectCoords j) (directions A (f t))).trans (hb ht).2
      rw [← directions_pull, h, finrank_top, finrank_pi, Fintype.card_coe] at hk
      exact hJ.not_ge hk
    obtain ⟨q,hq,hz⟩ := relation_on_ball Metric.isOpen_ball hc hg hA hd
    refine ⟨rename j q, fun h => hq (rename_injective j Subtype.val_injective (h.trans (map_zero _).symm)),
      ?_, fun t ht => ?_⟩
    · intro i hi
      obtain ⟨k, _, rfl⟩ := mem_vars_rename _ _ hi
      exact k.property
    rw [eval_rename]
    exact hz t ht
  let I := {J : Finset (Fin n) // p < J.card}
  choose q hn hv hz using fun J : I => he J.val J.property
  obtain ⟨b, hh⟩ := (finite_range (fun J : I => (q J).totalDegree)).bddAbove
  refine ⟨U, Metric.ball_mem_nhds 0 hR, b, fun J hJ => ?_⟩
  let i : I := ⟨J, hJ⟩
  exact ⟨q i, hn i, hh (mem_range_self i), hv i, fun t => hz i t.val t.property⟩

end
end ZilberPink.Coordinates.HorizontalDimension
