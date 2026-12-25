import ZilberPink.GlobalCounts.Theorem
import ZilberPink.GlobalCounts.Galois
import ZilberPink.TernaryDescent.Fields
import ZilberPink.BKUMain
import ZilberPink.AffineSingleReduction
import ZilberPink.PeriodExcessOptima

/-!
# Two arithmetic conditions equivalent to optimal finiteness

Test the transport of strict defect drops and a polynomial bound in the
field degree of optimal points. No comparison is assumed for a pair of
Hodge groups or for an individual integral tensor.

Induct on the irreducible input. Complementary sections give finiteness
of the proper positive-dimensional optima. Outside their union, strict
defect drop implies optimality. Enlarge the field to stabilize that union.
Countability forces each resulting orbit to be finite. The global count
applied to the orbit bounds the degree. Both tests remain open in general.
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates HorizontalDimension RankSections RationalAdvance
open private finite_zero from ZilberPink.Isolation.Atypical
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
local notation "Var" => Subvariety B.X

private theorem exceptional (Y : Var)
    (ih : ∀ Z < Y, (optimalPoints V Z).Finite) :
    ∃ D : Set B.X, IsClosed D ∧ (optimalPoints V Y ∩ D).Finite ∧
      ∀ x ∈ (Y : Set B.X), x ∉ D → V.data.e (point x) < V.data.e Y → x ∈ optimalPoints V Y := by
  let O := {W ∈ optima V.data.e (inside (Y : Set B.X)) | W < Y ∧ 0 < sdim W}
  have inc := sdim_strictMono B.smooth.1
  obtain ⟨F,hF,_,f,hi,hx⟩ := sections_exist V Y
  have ho : O.Finite := by
    have hr : O ⊆ relative V Y := fun _ h => relative_of_optimal h.1
    apply Set.Finite.of_finite_image _ (hi.mono hr)
    let G := {T ∈ F | T < Y}
    have hg : G.Finite := hF.subset fun _ h => h.1
    apply (hg.biUnion fun T ht => ih T ht.2).subset
    rintro _ ⟨W,hw,rfl⟩
    obtain ⟨T,ht,hs⟩ := hx W (hr hw)
    have hd := hs.cut.dim
    have hp := hw.2.2
    have hl : T < Y := lt_of_le_of_ne hs.cut.le_input (ne_of_apply_ne sdim (by omega))
    exact mem_iUnion₂.mpr ⟨T,⟨ht,hl⟩,hs.optimal hw.1⟩
  refine ⟨⋃ W ∈ O, (W : Set B.X),ho.isClosed_biUnion (fun W _ => W.isClosed),?_,?_⟩
  · refine (ho.biUnion fun W hw => ih W hw.2.1).subset ?_
    rintro x ⟨h,hw⟩
    obtain ⟨W,hw,hx⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨W,hw,singleton_subset_iff.mpr hx,fun Z hz hl =>
      h.2 Z (Subset.trans hz hw.2.1.le) hl⟩
  intro x hxy hx he
  obtain ⟨W,hw,hl,hd⟩ := exists_optimal_above sdim V.data.e (inside (Y : Set B.X)) (sdim Y)
    (fun _ h => inc.monotone h) (fun _ _ _ _ h => inc h)
    (show point x ≤ Y from singleton_subset_iff.mpr hxy)
  rcases hl.eq_or_lt with rfl | hl
  · exact hw
  have hp : 0 < sdim W := by simpa only [B.point_dim] using inc hl
  have hwy : W < Y := lt_of_le_of_ne hw.1 (ne_of_apply_ne V.data.e (hd.trans_lt he).ne)
  exact (hx (mem_iUnion₂.mpr ⟨W,⟨hw,hwy,hp⟩,hl.le rfl⟩)).elim

private theorem finite_of_open_count
    (h : ∀ Y : Var, 0 < sdim Y → V.data.p Y = sdim Y →
      ∀ D : Set B.X, IsClosed D →
        (∀ x ∈ (Y : Set B.X), x ∉ D → V.data.e (point x) < V.data.e Y →
          x ∈ optimalPoints V Y) → (optimalPoints V Y \ D).Finite) :
    V.FiniteOptima := by
  letI := B.M.noetherian
  letI : WellFoundedLT (Subvariety B.X) := StrictMono.wellFoundedLT
    (f := fun Z : Subvariety B.X => (⟨Z,Z.isClosed⟩ : TopologicalSpace.Closeds B.X))
    (fun _ _ hz => hz)
  have ht (Y : Var) : (optimalPoints V Y).Finite := by
    induction Y using (wellFounded_lt (α := Subvariety B.X)).induction with
    | h Y ih =>
      by_cases hd : 0 < sdim Y
      · rcases (optimalPoints V Y).eq_empty_or_nonempty with he | ⟨x,hx⟩
        · rw [he]; exact finite_empty
        obtain ⟨F,_,_,_,_,hf⟩ := sections_exist V Y
        obtain ⟨T,_,hs⟩ := hf _ (relative_of_optimal hx)
        have ht := hs.cut.dim
        rw [B.point_dim,add_zero] at ht
        have he := hs.cut.le_input.eq_or_lt.resolve_right
          (fun hl => (sdim_strictMono B.smooth.1 hl).ne ht)
        have hp := hs.period
        rw [he] at hp
        obtain ⟨D,hD,hi,hu⟩ := exceptional V Y ih
        rw [← inter_union_diff (optimalPoints V Y) D]
        exact hi.union (h Y hd hp D hD hu)
      · exact finite_zero (le_of_not_gt hd)
  intro A hA
  have hg (Y : Var) : (optima V.data.e (inside (Y : Set B.X))).Finite := by
    obtain ⟨F,hF⟩ := sections_exist V Y
    exact hF.finite_optima fun T _ => ht T
  apply ((finite_maximalMembers_inside hA).biUnion fun Y _ => hg Y).subset
  intro W hw
  obtain ⟨Y,hy,hl⟩ := exists_maximal_inside hA hw.1
  exact mem_iUnion₂.mpr ⟨Y,hy,hl,fun T ht hlt => hw.2 T (Subset.trans ht hy.1) hlt⟩

/-! ## Arithmetic conditions on optimal singletons -/

/-- After fixing finitely many coefficients, conjugates in the input of
optimal points still have defect strictly smaller than that of the input. -/
def ConjugateDrop (Y : Var) : Prop :=
  ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) →
    ∀ s, B.FieldAction σ s → ∀ x ∈ optimalPoints V Y,
      s x ∈ (Y : Set B.X) → V.data.e (point (s x)) < V.data.e Y

/-- Over each finitely generated field, bound the denominator by a
polynomial in the degree, only at optimal points of finite degree. -/
def DegreeEstimate (Y : Var) : Prop :=
  ∀ S : Finset ℂ, ∃ A k : ℕ, ∀ x ∈ optimalPoints V Y, ∀ j, B.M.rep x j ≠ 0 →
    let d := relDegree S (B.M.chart j x)
    0 < d → lieDenominator V (point x) ≤ A * (1 + d)^k

private theorem singleton_inj : Function.Injective (point : B.X → Var) :=
  fun x y he => (show x ∈ (point y : Set B.X) from he ▸ (show x ∈ (point x : Set B.X) from rfl))

private theorem necessary (h : V.FiniteOptima) (Y : Var) (hd : 0 < sdim Y) :
    ConjugateDrop V Y ∧ DegreeEstimate V Y := by
  have hf : (optimalPoints V Y).Finite := (h _ Y.isClosed).preimage singleton_inj.injOn
  obtain ⟨S,hS⟩ := B.parameters_closed hf.isClosed
  obtain ⟨N,hN⟩ := (hf.image fun x => lieDenominator V (point x)).bddAbove
  refine ⟨⟨S,fun σ hσ s hs x hx _ => ?_⟩,fun _ => ⟨N,0,fun x hx _ _ _ => ?_⟩⟩
  · have hy : s x ∈ optimalPoints V Y := (hS σ hσ s hs).le (mem_image_of_mem _ hx)
    have hn : point (s x) ≠ Y := ne_of_apply_ne sdim ((B.point_dim _).trans_lt hd).ne
    exact hy.2 Y Subset.rfl (lt_of_le_of_ne hy.1 hn)
  · simpa only [pow_zero,mul_one] using hN (mem_image_of_mem _ hx)

/-- Transport is required at the indicated starting points. Bounds
for optimal points must still apply to all the conjugates used. -/
def TransportFrom (Y : Var) (X : Set B.X) : Prop :=
  ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) →
    ∀ s, B.FieldAction σ s → ∀ x ∈ X,
      s x ∈ (Y : Set B.X) → V.data.e (point (s x)) < V.data.e Y

/-- Fixing the equations of the exceptional set lets strict drop replace
optimality at all conjugates of a sample away from that set. -/
private theorem orbit_lifts {Y : Var} {X : Set B.X} (hsx : X ⊆ optimalPoints V Y) (hd : TransportFrom V Y X) {D : Set B.X} (hD : IsClosed D)
    (hopt : ∀ x ∈ (Y : Set B.X), x ∉ D → V.data.e (point x) < V.data.e Y → x ∈ optimalPoints V Y) :
    ∃ S : Finset ℂ, ∀ x ∈ X \ D, ∀ j, B.M.rep x j ≠ 0 →
      ∀ u ∈ tupleOrbit (S : Set ℂ) (B.M.chart j x),
        ∃ y ∈ optimalPoints V Y, B.M.rep y j ≠ 0 ∧ B.M.chart j y = u := by
  classical
  obtain ⟨S,hS⟩ := hd
  obtain ⟨T,hT⟩ := B.parameters_action
  obtain ⟨U,hU⟩ := B.parameters_closed Y.isClosed
  obtain ⟨R,hR⟩ := B.parameters_closed hD
  refine ⟨S ∪ T ∪ U ∪ R,?_⟩
  rintro x ⟨hx,hn⟩ j hj u ⟨σ,hσ,rfl⟩
  obtain ⟨s,hs⟩ := hT σ (fun c hc => hσ c (by simp [hc]))
  have hy : s x ∈ (Y : Set B.X) := (hU σ (fun c hc => hσ c (by simp [hc])) s hs).le
    (mem_image_of_mem _ ((hsx hx).1 rfl))
  have hr := hR σ (fun c hc => hσ c (by simp [hc])) s hs
  have he := hS σ (fun c hc => hσ c (by simp [hc])) s hs x hx hy
  refine ⟨s x,hopt _ hy (fun h => hn (s.injective.mem_set_image.mp (hr.ge h))) he,?_,(hs.chart j x).symm⟩
  obtain ⟨c,hc,hc'⟩ := hs.rep x
  rw [hc']
  exact mul_ne_zero hc (by simpa using hj)

private theorem finite_off_closed_from {Y : Var} {X : Set B.X} (hsx : X ⊆ optimalPoints V Y) (hd : TransportFrom V Y X) (hb : DegreeEstimate V Y)
    {D : Set B.X} (hD : IsClosed D)
    (hopt : ∀ x ∈ (Y : Set B.X), x ∉ D → V.data.e (point x) < V.data.e Y → x ∈ optimalPoints V Y) :
    (X \ D).Finite := by
  classical
  obtain ⟨S,hS⟩ := orbit_lifts V hsx hd hD hopt
  obtain ⟨A,k,hb⟩ := hb S
  have hp := subpower_points V Y
  obtain ⟨N,hN⟩ := hp.bound_packets A k 1
  have hc : (optimalPoints V Y).Countable :=
    ((countable_relative V Y).preimage singleton_inj).mono fun _ h => relative_of_optimal h
  let M := 1 + A * (1 + N)^k
  obtain ⟨_,_,hf⟩ := hp 1 zero_lt_one
  have hM : 1 ≤ M := by unfold M; omega
  refine (hf M (by exact_mod_cast hM)).1.subset ?_
  intro x hx
  obtain ⟨j,hj⟩ := Segre.exists_nonzero (B.M.nonzero x)
  let v := B.M.chart j x
  let O := tupleOrbit (S : Set ℂ) v
  have hl := hS x hx j hj
  have hct : O.Countable := (hc.image (B.M.chart j)).mono fun u hu => by
    obtain ⟨y,hy,_,he⟩ := hl u hu
    exact ⟨y,hy,he⟩
  obtain ⟨ho,he⟩ := relDegree_orbit_of_countable hct
  let d := relDegree S v
  have hd : 0 < d := relDegree_pos_of_countable hct
  letI : Fintype O := ho.fintype
  choose y hy hj' hy' using fun w : O => hl w.val w.property
  have hi : Function.Injective y := fun u w h =>
    Subtype.ext ((hy' u).symm.trans ((congrArg (B.M.chart j) h).trans (hy' w)))
  let E := Finset.univ.image y
  have hn : E.card = d := by
    rw [show E.card = _ from Finset.card_image_of_injective _ hi, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact he
  have hdn : d ≤ N := by
    refine hN d E (by rw [hn,one_mul]) ?_
    rintro z hz
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨σ,hσ,he⟩ := w.property
    have hdw : relDegree S (B.M.chart j (y w)) = d := by
      rw [hy' w,← he,relDegree_conjugate _ _ hσ]
    have hbound := hb (y w) (hy w) j (hj' w)
    rw [hdw] at hbound
    exact ⟨hy w,hbound hd⟩
  have hden : lieDenominator V (point x) ≤ M := by
    calc
      _ ≤ A * (1 + d)^k := hb x (hsx hx.1) j hj hd
      _ ≤ A * (1 + N)^k := by gcongr
      _ ≤ M := by unfold M; omega
  exact ⟨hsx hx.1,by exact_mod_cast hden⟩

theorem finite_from {Y : Var} {X : Set B.X} (hsx : X ⊆ optimalPoints V Y) (hd : TransportFrom V Y X)
    (he : DegreeEstimate V Y) (hl : ∀ Z < Y, (optimalPoints V Z).Finite) : X.Finite := by
  obtain ⟨D,hD,hi,hu⟩ := exceptional V Y hl
  rw [← inter_union_diff X D]
  exact (hi.subset (inter_subset_inter_left _ hsx)).union (finite_off_closed_from V hsx hd he hD hu)

/-- In every dimension it suffices to transport the strict point defect
drop and to compare the denominator with the relative degree. Neither
comparison is assumed on positive-dimensional optima. -/
theorem finiteOptima_iff_conjugate_degree :
    V.FiniteOptima ↔ ∀ Y : Var, 0 < sdim Y → V.data.p Y = sdim Y →
      ConjugateDrop V Y ∧ DegreeEstimate V Y := by
  refine ⟨fun h Y hd _ => necessary V h Y hd, fun h => finite_of_open_count V ?_⟩
  intro Y hd hp D hD hu
  obtain ⟨ht,hb⟩ := h Y hd hp
  exact finite_off_closed_from V Subset.rfl ht hb hD hu

end
end ZilberPink.ConjugateCount

namespace ZilberPink.Coordinates.BKU

open ConjugateCount
noncomputable section

/-- The comparisons on single moving weight-zero systems suffice. The
affine-open and rank conditions are those of `AffineSingleBound`.
The closed input and the base can have arbitrary complex coefficients. -/
theorem conjecture_iff_conjugate_degree :
    Conjecture ↔
      ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0),
        let B := AffinePrincipal.obj p hp
        ∀ (W : WeightedVariation B.M 0) (z : B.X), W.V.FullMonodromyLie B.smooth z →
          4 ≤ W.r → (∀ x, W.V.monodromyDimension x = W.r) →
          0 < d → W.V.data.p (whole B.X) = d → (d : ℤ) < W.V.data.a (whole B.X) →
          ∀ Y : Subvariety B.X, 0 < sdim Y → W.V.data.p Y = sdim Y →
            ConjugateDrop W.V Y ∧ DegreeEstimate W.V Y := by
  constructor
  · intro h d p hp B W z _ _ _ _ _ _
    have hz := zilberPink_iff_moving_generic_bound.mpr
      (analyticZilberPink_iff_moving.mp (conjecture_iff_analytic.mp h))
    exact (finiteOptima_iff_conjugate_degree W.V).mp
      ((zilberPink_iff_numerical_nondensity.mp hz).finiteOptima B W.V)
  intro h
  apply conjecture_iff_analytic.mpr
  apply analyticZilberPink_iff_single.mpr
  intro d p hp B W z hF hr hm hd he ha
  have hf := (finiteOptima_iff_conjugate_degree W.V).mpr (h d p hp W z hF hr hm hd he ha)
  exact Variation.openOrbitBound_of_numerical_nondense B.smooth (W.V.numerical_nondense_of_finiteOptima hf)

end
end ZilberPink.Coordinates.BKU
