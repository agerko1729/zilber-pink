import ZilberPink.ModelConjugation.Criterion
import ZilberPink.ModelConjugation.Propagation
import ZilberPink.ModelConjugation.Stationary
import ZilberPink.ModelConjugation.Submersion
import ZilberPink.MovingPeriods.Correspondence
import ZilberPink.MovingPeriods.Density
import ZilberPink.PeriodModelComparison

/-!
# Equal-rank matches in a filled target

Translate the initial match to an open set controlling period fibers.
The special enlargement for the joint variation with the source fiber
held fixed then fills its moving orbit. Points realizing the stationary
rank are dense there, and projection to the target loses no rank.
-/

namespace ZilberPink.Coordinates.WeightedVariation

open Set
noncomputable section

variable {A B : ModelObj} {w : ℤ} {U : WeightedVariation A.M w} {T : WeightedVariation B.M w}
    {x : A.X} {y : B.X}

private theorem match_in_open (T : WeightedVariation B.M w) (y : B.X)
    (h : T.V.data.a (whole B.X) ≤ T.V.data.p (whole B.X))
    {O : Set B.X} (ho : IsOpen O) (hn : O.Nonempty) :
    ∃ z ∈ O, T.OrbitMatch (A := B) (B := B) T y z := by
  obtain ⟨P,hp,he,hs⟩ := T.V.exists_open_submersive (B := B) h
  obtain ⟨z,⟨hz,_⟩,Y,hy,hr,_,hg⟩ := T.V.exists_match_in_open (B := B) y
    (ho.inter hp) (nonempty_preirreducible_inter ho hp hn he) (fun a ha => hs a ha.2)
  let F : WeightedVariation (B.product B).M w := pullback (B.M.regular_fst B.M) T
  let G : WeightedVariation (B.product B).M w := pullback (B.M.regular_snd B.M) T
  have ht : (F.plus G).V.data.a Y ≤ G.V.data.a Y := by
    have hh : (F.plus G).V.data.a Y ≤ (G.plus F).V.data.a Y :=
      (G.V.directSum_rank_comm (B := B.product B) F.V (F.weight.trans G.weight.symm) Y).le
    exact (hh.trans hr).trans_eq
      (((T.V.pullback_ranks (B.M.regular_snd B.M) B.smooth Y).2.trans (congrArg _ hg)).symm)
  let a : (B.product B).X := ⟨y,z⟩
  have hh := ((MovingField.right F G).equal_on (A := B.product B) ht).1 (point a)
    (singleton_subset_iff.mpr hy)
  rw [Variation.domain_point,Variation.domain_point] at hh
  exact ⟨z,hz,hh⟩

/-- A match with a system filling its domain can be made equal in both
individual ranks and the joint rank in any nonempty Zariski open. -/
theorem OrbitMatch.equal_in_open (h : U.OrbitMatch (A := A) (B := B) T x y)
    (ht : T.V.data.a (whole B.X) ≤ T.V.data.p (whole B.X))
    {O : Set B.X} (ho : IsOpen O) (hn : O.Nonempty) :
    ∃ v ∈ O, U.OrbitMatch (A := A) (B := B) T x v ∧ U.V.pointOrbitRank x = T.V.pointOrbitRank v := by
  let b := whole B.X
  let C := pullback (B.M.regular_const A.M x) U
  let J := C.plus T
  have hc : C.V.data.p b = 0 :=
    congrArg (fun n : ℕ => (n : ℤ)) (period_zero_of_fixed_flags C.V b (fun _ _ _ _ _ _ _ _ => rfl))
  have ha : U.V.pointOrbitRank x = C.V.data.a b := by
    obtain ⟨u,_,hu⟩ := (C.V.domain_isGreatest b).1
    exact hu
  obtain ⟨P,hp,he,hb⟩ := T.V.exists_open_fiber_bound B.smooth
  obtain ⟨z,⟨hz,hpz⟩,hm⟩ := match_in_open (B := B) T y ht (ho.inter hp)
    (nonempty_preirreducible_inter ho hp hn he)
  have hr : J.V.pointOrbitRank z = T.V.pointOrbitRank z := h.trans hm
  obtain ⟨Z,hZ,hi,hmax⟩ := J.V.exists_special_above B.smooth.1 (point z)
  have hzZ : z ∈ (Z : Set B.X) := hi rfl
  have hJ : J.V.data.a Z = T.V.pointOrbitRank z :=
    (J.V.domain_eq_smooth B.smooth hi hmax.symm).symm.trans ((J.V.domain_point z).trans hr)
  have hR : J.V.LocalHodgeRepresentation T.V := MovingField.right C T
  have hL : J.V.LocalHodgeRepresentation C.V := MovingField.left C T
  have hZT : J.V.data.a Z ≤ T.V.data.a Z :=
    hJ.le.trans ((T.V.domain_isGreatest Z).2 ⟨z,hzZ,rfl⟩)
  have hd : J.V.data.a Z - J.V.data.p Z ≤ C.V.data.a b := by
    have hdim : sdim b - sdim Z ≤ J.V.data.a b - J.V.data.a Z :=
      (J.V.data_bounds B.smooth).codim_le hZ (le_whole Z)
    have hfib : sdim Z - T.V.data.p Z ≤ sdim b - T.V.data.p b := hb Z ⟨z,hzZ,hpz⟩
    have hsum : J.V.data.a b ≤ C.V.data.a b + T.V.data.a b :=
      C.V.directSum_domain_le T.V (C.weight.trans T.weight.symm) b
    have hper := hR.period_le B.smooth Z
    change T.V.data.a b ≤ T.V.data.p b at ht
    omega
  have hmov : J.V.restrictedMonodromyRank Z ≤ J.V.data.p Z := by
    have h₀ := C.V.restricted_rank_zero (B := B) hc
    have hmono : J.V.restrictedMonodromyRank b ≤ C.V.restrictedMonodromyRank b + T.V.restrictedMonodromyRank b :=
      (Variation.plus_monodromy_bounds (B := B) C T b).1
    have hm' := (T.V.restrictedMonodromyRank_bounds b).2
    have hl := hL.period_add_orbit_le_of_zero B.smooth hc
    have hper := hR.period_le B.smooth b
    have hant : J.V.data.a b - J.V.restrictedMonodromyRank b ≤
        J.V.data.a Z - J.V.restrictedMonodromyRank Z := J.V.stationary_rank_antitone (le_whole Z)
    change T.V.data.a b ≤ T.V.data.p b at ht
    omega
  obtain ⟨v,hv,hvZ,hvJ⟩ := mem_closure_iff.mp (J.V.dense_of_full_moving hmov hzZ) O ho hz
  have hh := (hR.equal_on (A := B) hZT).1 (point v) (singleton_subset_iff.mpr hvZ)
  rw [Variation.domain_point,Variation.domain_point] at hh
  have hl : U.V.pointOrbitRank x ≤ J.V.pointOrbitRank v := (hL.preferred v).choose_spec.self.pointOrbitRank_le
  exact ⟨v,hv,hh,(le_antisymm hl ((hvJ.trans hd).trans_eq ha.symm)).trans hh⟩

theorem OrbitMatch.equal_of_filling (h : U.OrbitMatch (A := A) (B := B) T x y)
    (ht : T.V.data.a (whole B.X) ≤ T.V.data.p (whole B.X)) :
    ∃ v, U.OrbitMatch (A := A) (B := B) T x v ∧ U.V.pointOrbitRank x = T.V.pointOrbitRank v := by
  obtain ⟨v,_,hv⟩ := h.equal_in_open ht isOpen_univ univ_nonempty
  exact ⟨v,hv⟩

end
end ZilberPink.Coordinates.WeightedVariation

/-!
## Descent of orbit dimension along dominant correspondences

The coefficient field must stabilize only finitely many correspondences.
Choose one dominant over the input, use a relative open in its image,
and continue on the finitely many remaining components.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set WeightedVariation
noncomputable section
variable {A B : ModelObj} {r s : ℕ} {w : ℤ}
local notation "D" => A.product B
local notation "F" => A.M.regular_fst B.M
local notation "G" => A.M.regular_snd B.M

private theorem parameters_projection {V : Variation A.M r} {W : Variation B.M s}
    (h : DomainInvariant (B:=B) W) (Z : Subvariety (A.product B).X)
    (hz : ∀ z ∈ (Z : Set (A.product B).X), V.pointOrbitRank z.fst = W.pointOrbitRank z.snd) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (L : Action A σ) z, z ∈ (Z : Set (A.product B).X) →
      V.pointOrbitRank (L.e z.fst) = V.pointOrbitRank z.fst := by
  obtain ⟨S,hS⟩ := h.pullback (C:=D) G
  obtain ⟨T,hT⟩ := parameters_action D
  obtain ⟨P,hP⟩ := parameters_map D A F
  obtain ⟨Q,hQ⟩ := parameters_closed D Z.isClosed
  refine ⟨S ∪ T ∪ P ∪ Q,fun σ hσ L z hm => ?_⟩
  obtain ⟨J⟩ := hT σ (fun c hc => hσ c (by simp [hc]))
  have he := hP σ (fun c hc => hσ c (by simp [hc])) J L z
  have hu := hQ σ (fun c hc => hσ c (by simp [hc])) J
  have hv := hS σ (fun c hc => hσ c (by simp [hc])) J (point z)
  let R : Variation (A.product B).M s := W.pullback G
  change R.data.a (J.var (point z)) = R.data.a (point z) at hv
  rw [J.point,R.domain_point,R.domain_point] at hv
  exact (congrArg V.pointOrbitRank he.symm).trans
    ((hz (J.e z) (hu.le (mem_image_of_mem _ hm))).trans (hv.trans (hz z hm).symm))

theorem invariant_of_correspondences {V : Variation A.M r} {W : Variation B.M s}
    (h : DomainInvariant (B:=B) W)
    (hr : ∀ Y : Subvariety A.X, ∃ Z : Subvariety (A.product B).X, (F).imageClosure Z = Y ∧
      ∀ z ∈ (Z : Set (A.product B).X), V.pointOrbitRank z.fst = W.pointOrbitRank z.snd) :
    DomainInvariant (B:=A) V := by
  classical
  letI := A.M.noetherian
  letI : WellFoundedLT (Subvariety A.X) := StrictMono.wellFoundedLT
    (f := fun Y : Subvariety A.X => (⟨Y,Y.isClosed⟩ : TopologicalSpace.Closeds A.X)) (fun _ _ h => h)
  suffices aux : ∀ Y : Subvariety A.X, ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (L : Action A σ) x,
      x ∈ (Y : Set A.X) → V.pointOrbitRank (L.e x) = V.pointOrbitRank x by
    obtain ⟨S,hS⟩ := aux (whole A.X)
    exact domainInvariant_of_points ⟨S,fun σ hσ L x => (hS σ hσ L x (mem_univ x)).le⟩
  intro Y
  induction Y using WellFoundedLT.induction with
  | ind Y ih =>
    obtain ⟨Z,hY,hZ⟩ := hr Y
    obtain ⟨S,hS⟩ := parameters_projection h Z hZ
    obtain ⟨U,hU,⟨x,hx,hux⟩,hm⟩ := (F).exists_open_in_image Z
    rw [hY] at hx hm
    let C := (Y : Set A.X) ∩ Uᶜ
    have hc : IsClosed C := Y.isClosed.inter hU.isClosed_compl
    let I := maximalMembers (inside C)
    haveI : Finite I := (finite_maximalMembers_inside hc).to_subtype
    have hl (i : I) : i.val < Y :=
      lt_of_le_of_ne (i.property.1.trans inter_subset_left) (fun he => (i.property.1 (he.ge hx)).2 hux)
    obtain ⟨T,hT⟩ := parameters_all (fun i : I => ih _ (hl i))
    refine ⟨S ∪ T,fun σ hσ L t ht => ?_⟩
    by_cases hu : t ∈ U
    · obtain ⟨z,hz,rfl⟩ := hm ⟨ht,hu⟩
      exact hS σ (hσ.mono Finset.subset_union_left) L z hz
    obtain ⟨K,hK,he⟩ := exists_maximal_inside hc
      (show point t ∈ inside C from singleton_subset_iff.mpr ⟨ht,hu⟩)
    exact hT σ (hσ.mono Finset.subset_union_right) ⟨K,hK⟩ L t (he rfl)

variable {U C : WeightedVariation A.M w} {T : WeightedVariation B.M w}

theorem invariant_of_matches (hm : U.EqualMatches (A:=A) (B:=B) T) (h : DomainInvariant (B:=B) T.V) :
    DomainInvariant (B:=A) U.V := by
  apply invariant_of_correspondences h
  intro Y
  obtain ⟨Z,hY,hZ⟩ := hm.correspondence Y
  refine ⟨Z,hY,fun z hz => ?_⟩
  let L : WeightedVariation (A.product B).M w := pullback F U
  let R : WeightedVariation (A.product B).M w := pullback G T
  have ht : point z ≤ Z := singleton_subset_iff.mpr hz
  have hl := ((MovingField.left L R).equal_on (A:=D) (Y:=Z) hZ.1).1 _ ht
  have hr := ((MovingField.right L R).equal_on (A:=D) (Y:=Z) hZ.2).1 _ ht
  exact (L.V.domain_point z).symm.trans ((hl.symm.trans hr).trans (R.V.domain_point z))

theorem invariant_of_matches_stationary (hm : U.EqualMatches (A:=A) (B:=B) T)
    (h : RegularSource (B:=B) T) (hc : C.V.data.p (whole A.X) = 0) :
    DomainInvariant (B:=A) (U.plus C).V := by
  let x := Classical.arbitrary A.X
  let E := pullback (B.M.regular_const A.M x) C
  have he : E.V.data.p (whole B.X) = 0 :=
    le_antisymm ((C.V.pullback_period (B.M.regular_const A.M x) A.smooth _).le.trans
      ((C.V.period_mono (le_whole _)).trans_eq hc)) (Int.natCast_nonneg _)
  apply invariant_of_correspondences (h.adjoin_still he)
  intro Y
  obtain ⟨Z,hY,hZ⟩ := hm.correspondence Y
  exact ⟨Z,hY,fun _ hz => hZ.constant C hc x hz⟩

end
end ZilberPink.Coordinates.ModelConjugation

/-!
## A comparison at one fiber suffices for conjugation

Compare one fiber of maximal orbit dimension with a fiber of a
variation whose periods fill its domain. It suffices that the joint
orbit dimension equal the target dimension. There need be no map
between the bases. The resulting invariance also holds after adding
stationary factors on the source.
-/

namespace ZilberPink.Coordinates
open Set WeightedVariation ModelConjugation
noncomputable section
variable {A B : ModelObj} {w v : ℤ}
    {U C : WeightedVariation A.M w} {S : WeightedVariation A.M v} {T : WeightedVariation B.M w}

theorem WeightedVariation.OrbitMatch.equalMatches {x : A.X} {y : B.X}
    (h : U.OrbitMatch (A:=A) (B:=B) T x y) (hx : U.V.pointOrbitRank x = U.V.data.a (whole A.X))
    (ht : T.V.data.a (whole B.X) ≤ T.V.data.p (whole B.X)) : U.EqualMatches (A:=A) (B:=B) T := by
  intro t
  obtain ⟨z,hz⟩ := (h.plots hx ht).points t
  exact hz.equal_of_filling ht

namespace ModelConjugation
/-- A single comparison of Hodge structures in a common weight. -/
def FillingComparison (U : WeightedVariation A.M w) : Prop :=
  ∃ (B : ModelObj) (T : WeightedVariation B.M w) (x : A.X) (y : B.X),
    T.V.data.a (whole B.X) ≤ T.V.data.p (whole B.X) ∧
    U.V.pointOrbitRank x = U.V.data.a (whole A.X) ∧ U.OrbitMatch (A:=A) (B:=B) T x y

theorem FillingComparison.of_plots (h : U.PlotMatch (A:=A) (B:=B) T)
    (ht : T.V.data.a (whole B.X) ≤ T.V.data.p (whole B.X)) : FillingComparison (A:=A) U := by
  obtain ⟨x,y,hx,hy⟩ := (plotMatch_iff_generic ht).mp h
  exact ⟨B,T,x,y,ht,hx,hy⟩

theorem RegularSource.comparison (h : RegularSource (B:=A) U) : FillingComparison (A:=A) U := by
  obtain ⟨D,W,hw,f,hf,rfl⟩ := h
  exact FillingComparison.of_plots (U:=WeightedVariation.pullback hf W) (.of_pullback hf (.refl _)) hw

theorem FillingComparison.of_match (h : FillingComparison (A:=B) T) (k : U.PlotMatch (A:=A) (B:=B) T) :
    FillingComparison (A:=A) U := by
  obtain ⟨D,W,x,y,hw,hx,hxy⟩ := h
  obtain ⟨u,_,hu⟩ := (U.V.domain_isGreatest (whole A.X)).1
  obtain ⟨v,hv⟩ := k.points u
  obtain ⟨t,ht⟩ := (hxy.plots hx hw).points v
  exact ⟨D,W,u,t,hw,hu,hv.trans ht⟩

theorem FillingComparison.plus (h : FillingComparison (A:=A) U) (k : FillingComparison (A:=A) C) :
    FillingComparison (A:=A) (U.plus C) := by
  obtain ⟨D,R,x,y,hr,hx,hxy⟩ := h
  obtain ⟨E,W,t,z,hw,ht,htz⟩ := k
  have hv : RegularSource (B:=D.product E) (R.externalPair (A:=D) (B:=E) W) :=
    ((RegularSource.self R hr).pullback (A:=D.product E) (D.M.regular_fst E.M)).plus
      ((RegularSource.self W hw).pullback (A:=D.product E) (D.M.regular_snd E.M))
  exact hv.comparison.of_match ((hxy.plots hx hr).plus (htz.plots ht hw))

theorem FillingComparison.pullback (h : FillingComparison (A:=A) U)
    {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f) : FillingComparison (A:=B) (pullback hf U) := by
  obtain ⟨D,W,x,y,hw,hx,hxy⟩ := h
  obtain ⟨z,_,hz⟩ := ((U.V.pullback hf).domain_isGreatest (whole B.X)).1
  obtain ⟨t,ht⟩ := (hxy.plots hx hw).points (f z)
  exact ⟨D,W,z,t,hw,hz,ht⟩

theorem FillingComparison.invariant (h : FillingComparison (A:=A) U) : DomainInvariant (B:=A) U.V := by
  obtain ⟨D,W,x,y,hw,hx,hxy⟩ := h
  exact invariant_of_matches (hxy.equalMatches hx hw) (invariant_filling W.V hw)

theorem FillingComparison.adjoin (h : FillingComparison (A:=A) U) (hc : C.V.data.p (whole A.X) = 0) :
    DomainInvariant (B:=A) (U.plus C).V := by
  obtain ⟨D,W,x,y,hw,hx,hxy⟩ := h
  exact invariant_of_matches_stationary (hxy.equalMatches hx hw) (RegularSource.self W hw) hc

theorem FillingComparison.of_representation (h : FillingComparison (A:=A) U)
    (hk : U.V.LocalHodgeRepresentation C.V) : FillingComparison (A:=A) C := by
  obtain ⟨D,W,x,y,hw,hx,hxy⟩ := h
  obtain ⟨z,_,hz⟩ := (C.V.domain_isGreatest (whole A.X)).1
  obtain ⟨t,ht⟩ := (hxy.plots hx hw).points z
  obtain ⟨φ,hφ⟩ := hk.preferred z
  exact ⟨D,W,z,t,hw,hz,orbitMatch_of_represented_match C W ht hφ.self (.refl _) rfl⟩

theorem FillingComparison.sum {L : List (WeightedVariation A.M w)}
    (h : ∀ U ∈ L, FillingComparison (A:=A) U) : FillingComparison (A:=A) (sum L) := by
  induction L with
  | nil => exact (regularSource_sum (B:=A) [] (by simp)).comparison
  | cons U L ih => exact (h U (.head _)).plus (ih fun V hv => h V (.tail _ hv))

/-- The summands can have joint relations, including with the stationary part. -/
theorem invariant_compared_sum (L : List (WeightedVariation A.M w))
    (h : ∀ U ∈ L, 0 < U.V.data.p (whole A.X) → FillingComparison (A:=A) U) :
    DomainInvariant (B:=A) (sum L).V := by
  let E := whole A.X
  let M := L.filter (fun U => U.V.data.p E ≠ 0)
  let C := JointCentralizer.stationary (B:=A) E L
  have hm : FillingComparison (A:=A) (sum M) := FillingComparison.sum (fun U hu =>
    h U (List.mem_filter.mp hu).1 (lt_of_le_of_ne (Int.natCast_nonneg _) (of_decide_eq_true (List.mem_filter.mp hu).2).symm))
  have he (U : WeightedVariation A.M w) : U ∈ L ↔ U ∈ M ++ C := by
    by_cases hp : U.V.data.p E = 0 <;> simp [M,C,JointCentralizer.stationary,hp]
  have hr : SpinSweep.Preserves (B:=A) (sum L) (sum (M ++ C)) :=
    SpinSweep.Preserves.of_both
      (representation_sum _ (fun T hT => (quotient_of_mem ((he T).mpr hT)).representation))
      (representation_sum _ (fun T hT => (quotient_of_mem ((he T).mp hT)).representation))
  change Invariant (B:=A) (sum L).V.data.a
  rw [funext hr.orbit,sum_append]
  exact hm.adjoin (JointCentralizer.stationary_period (B:=A) E L)

end ModelConjugation

theorem ModelConjugation.FillingComparison.frozen_pair {W : WeightedVariation B.M w} (h : FillingComparison (A:=B) W) (u : B.X) :
    DomainInvariant (B:=B) (W.V.frozenPair u) :=
  ((h.pullback (B:=B) (B.M.regular_const B.M u)).plus h).invariant

open SpinSweep
theorem SpinSweep.Preserves.invariant_of_comparison (h : Preserves (B:=A) S (U.plus C))
    (hc : C.V.data.p (whole A.X) = 0) (hm : FillingComparison (A:=A) U) :
    DomainInvariant (B:=A) S.V := by
  change Invariant (B:=A) S.V.data.a
  rw [funext h.orbit]
  exact hm.adjoin hc

end
end ZilberPink.Coordinates
