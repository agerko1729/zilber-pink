import ZilberPink.ABZExceptional
import ZilberPink.CompactCounts.WeilHeight
import ZilberPink.EllipticModularTransfer
import ZilberPink.ModularDescentOrdinary
import ZilberPink.PointDenseDrops
import ZilberPink.TriangleCuspInvariants

/-!
# Height of a tuple of Legendre parameters

Writing t = x(1−x), the cubic relation 256(1−t)³ = jt²
first bounds the height of t. The quadratic then bounds the
height of x. These estimates are independent of the field degree.
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates ModelObj AffineLine Legendre Factors TriangleCusp
open scoped NumberField
noncomputable section

variable {K : Type} [Field K] [NumberField K]

open Height in
private theorem parameter_le (x : K) (hx : x ≠ 0) (hy : x ≠ 1) :
    logHeight₁ x ≤ logHeight₁ (256*(1-x+x^2)^3 / (x^2*(1-x)^2)) + 12*Module.finrank ℚ K := by
  let t := x*(1-x)
  let j := 256*(1-x+x^2)^3 / (x^2*(1-x)^2)
  have ht : (1-t)^3 = (j*t^2) * ((2 : K)^8)⁻¹ := by
    unfold j t
    field_simp [sub_ne_zero.mpr hy.symm]
    ring
  have h₁ := logHeight₁_add_le (1 : K) 1
  have h₂ := logHeight₁_sub_le (1 : K) (1-t)
  have h₃ := logHeight₁_mul_le j (t^2)
  have h₄ := logHeight₁_mul_le (j*t^2) ((2 : K)^8)⁻¹
  have h₅ := logHeight₁_sub_le x t
  rw [← ht] at h₄
  rw [show x - t = x^2 by unfold t; ring] at h₅
  simp only [NumberField.totalWeight_eq_finrank, one_add_one_eq_two, logHeight₁_pow,
    logHeight₁_inv, logHeight₁_one, Nat.cast_ofNat, sub_sub_cancel] at h₁ h₂ h₃ h₄ h₅
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K)) hl
  change logHeight₁ x ≤ logHeight₁ j + _
  linarith only [h₁, h₂, h₃, h₄, h₅, hh]

private theorem segre_bound (σ : K →+* ℂ) {k : ℕ} (x : (power k).X) (w : Fin k → K)
    (he : ∀ i, σ (w i) = coord (origin.slot line k i x)) :
    ∃ (a : ℂ) (u : Fin (power k).n → K), a ≠ 0 ∧
      (∀ i, (power k).M.rep x i = a * σ (u i)) ∧ Height.logHeight u ≤ ∑ i, Height.logHeight₁ (w i) := by
  induction k with
  | zero =>
    let M : ProjectiveModel origin.X 1 := origin.M
    obtain ⟨j, hj⟩ := Segre.exists_nonzero (M.nonzero x)
    refine ⟨M.rep x j, fun _ => 1, hj, ?_, ?_⟩
    · intro i
      rw [map_one, mul_one]
      exact congrArg (M.rep x) (Subsingleton.elim _ _)
    change Height.logHeight (fun _ : Fin 1 => (1:K)) ≤ _
    simp only [Height.logHeight_eq_zero_of_subsingleton, Fin.sum_univ_zero, le_refl]
  | succ k ih =>
    obtain ⟨a, u, ha, hu, hb⟩ := ih x.fst (fun i => w i.succ) (fun i => he i.succ)
    let v : Fin 2 → K := ![1,w 0]
    have hv : ∀ i, line.M.rep x.snd i = σ (v i) := by
      intro i
      fin_cases i
      · exact (map_one σ).symm
      · exact (he 0).symm
    let e : Fin ((power k).n * 2) → Fin (power k).n × Fin 2 := finProdFinEquiv.symm
    let y := u ∘ Prod.fst ∘ e
    let z := v ∘ Prod.snd ∘ e
    refine ⟨a, y*z, ha, ?_, ?_⟩
    · have ht : ((power k).M.segre line.M).rep x = fun i => a * σ ((y*z) i) := by
        refine Segre.ext fun i j => ?_
        rw [ProjectiveModel.segre_rep_index, hu, hv]
        simp only [Pi.mul_apply, y, z, Function.comp_apply, e, Segre.index, Equiv.symm_apply_apply,
          map_mul, mul_assoc]
      exact congrFun ht
    have hh : Height.logHeight v = Height.logHeight₁ (w 0) :=
      (Height.logHeight_swap _ _).trans (Height.logHeight₁_eq_logHeight _).symm
    rw [Fin.sum_univ_succ, add_comm (Height.logHeight₁ (w 0))]
    exact (Height.logHeight_mul_le y z).trans (add_le_add
      ((Height.logHeight_comp_le _ u).trans hb) ((Height.logHeight_comp_le _ v).trans_eq hh))

/-- The bound uses the Segre embedding of the ordinary Legendre power. -/
theorem projectiveHeight_of_invariants {k : ℕ} {x : (power k).X} {H : ℝ}
    (h : coordinateHeights (js (origin.slot line k) x) H) :
    ProjectiveHeightAtMost (power k) x (k*(H+12)) := by
  let t := values (origin.slot line k) x
  have ha (i) : IsAlgebraic ℚ (t i) :=
    ModularDescent.algebraic_preimage (coord_notMem _) (fun σ => σ.fix (h i).1)
  let L := IntermediateField.adjoin ℚ (range t)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact (ha i).isIntegral)
  have : NumberField L := NumberField.of_module_finite ℚ L
  let w (i) : L := ⟨t i, IntermediateField.subset_adjoin ℚ _ (mem_range_self i)⟩
  let σ := algebraMap L ℂ
  have hb (i) : Height.logHeight₁ (w i) ≤ (H+12) * Module.finrank ℚ L := by
    let u := w i
    have hn : σ u ≠ 0 ∧ σ u ≠ 1 := by
      change t i ≠ 0 ∧ t i ≠ 1
      simpa [twice] using (show t i ∉ twice from coord_notMem _)
    let j := 256*(1-u+u^2)^3 / (u^2*(1-u)^2)
    have he : σ j = js (origin.slot line k) x i := by
      simp only [j, map_div₀, map_mul, map_ofNat, map_pow, map_add, map_sub, map_one]
      rfl
    have h' := h i
    rw [← he] at h'
    have hh : Height.logHeight₁ j ≤ H * Module.finrank ℚ L := by
      rw [← div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos)]
      exact h'.2.root (minpoly.irreducible h'.1.isIntegral) (isRoot_of_eval j (minpoly.aeval ℚ (σ j)))
    rw [add_mul]
    exact (parameter_le u ((map_ne_zero σ).mp hn.1) (fun he => hn.2 (he ▸ map_one σ))).trans
      (add_le_add_left hh _)
  obtain ⟨a, v, ha, he, hv⟩ := segre_bound σ x w (fun _ => rfl)
  refine ⟨L, inferInstance, inferInstance, σ, v, a, ha, he, ?_⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos)]
  exact hv.trans ((Finset.sum_le_sum fun i _ => hb i).trans_eq (by simp [mul_assoc]))

end
end ZilberPink.ConjugateCount

/-!
## Counting optimal points above a prescribed subset

Away from the exceptional set an optimal point projects to an optimal
point and is a component of its fiber. On the exceptional set repeat
the argument with a smaller closed input.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.RegularInCharts

open Set TopologicalSpace
noncomputable section

variable {A B : ModelObj} {r s : ℕ} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (V : Variation B.M r)

private theorem image_single (x : A.X) :
    hf.imageClosure (ZilberPink.point x) = ZilberPink.point (f x) := by
  apply SetLike.coe_injective
  change closure (f '' {x}) = {f x}
  simp

private theorem finite_on_components {e : Subvariety A.X → ℤ} {E D : Set A.X}
    (hD : IsClosed D) (h : ∀ Y ∈ maximalMembers (inside D),
      {x ∈ E | ZilberPink.point x ∈ optima e (inside (Y : Set A.X))}.Finite) :
    {x ∈ E | ZilberPink.point x ∈ optima e (inside D)}.Finite := by
  letI := A.M.noetherian
  refine ((finite_maximalMembers_inside hD).biUnion h).subset ?_
  rintro x ⟨hx, ho⟩
  obtain ⟨Y, hY, hxy⟩ := exists_maximal_inside hD ho.1
  exact mem_iUnion₂.mpr ⟨Y, hY, hx, optimal_restrict ho hxy hY.1⟩

/-- The target set need not be algebraic. Only the optimal points in
that set have to be finite on each irreducible target input. -/
theorem finite_optimal_points_over {E : Set B.X}
    (h : ∀ Y : Subvariety B.X, {y ∈ E | ZilberPink.point y ∈ optima V.data.e (inside (Y : Set B.X))}.Finite)
    {D : Set A.X} (hD : IsClosed D) :
    {x ∈ f ⁻¹' E | ZilberPink.point x ∈ optima (V.pullback hf).data.e (inside D)}.Finite := by
  letI := A.M.noetherian
  letI : WellFoundedLT (Subvariety A.X) :=
    StrictMono.wellFoundedLT (f := fun Y : Subvariety A.X => (⟨Y, Y.isClosed⟩ : Closeds A.X))
      (fun _ _ hlt => hlt)
  let e := (V.pullback hf).data.e
  have hi : Function.Injective (ZilberPink.point : A.X → Subvariety A.X) :=
    fun x y he => he.le (mem_singleton x)
  have ht (Y : Subvariety A.X) :
      {x ∈ f ⁻¹' E | ZilberPink.point x ∈ optima e (inside (Y : Set A.X))}.Finite := by
    induction Y using (wellFounded_lt (α := Subvariety A.X)).induction with
    | h Y ih =>
      have he := hf.exceptional_lt Y
      have hc : IsClosed (hf.exceptional Y) := isClosed_closure
      have hu := finite_on_components hc (fun Z hZ => ih Z (show (Z : Set A.X) ⊂ Y from hZ.1.trans_lt he))
      have hv (y : B.X) :
          (ZilberPink.point ⁻¹' maximalMembers (inside ((Y : Set A.X) ∩ f ⁻¹' {y}))).Finite :=
        (finite_maximalMembers_inside (Y.isClosed.inter (isClosed_singleton.preimage hf.continuous))).preimage hi.injOn
      apply (hu.union ((h (hf.imageClosure Y)).biUnion (fun y _ => hv y))).subset
      rintro x ⟨hx, ho⟩
      by_cases hl : (ZilberPink.point x : Set A.X) ⊆ hf.exceptional Y
      · exact Or.inl ⟨hx, optimal_restrict ho hl he.le⟩
      have ha := hf.optimal_image V B.smooth ho (hf.liftsDimensions_of_not_subset Y _ ho.1 hl)
      have hb := hf.optimal_component V B.smooth ho
      rw [image_single hf x] at ha hb
      exact Or.inr (mem_iUnion₂.mpr ⟨f x, ⟨hx, ha⟩, hb⟩)
  exact finite_on_components hD (fun Y _ => ht Y)

include hf in
/-- If the fibers are finite on the correspondence and the ranks agree
there, every lift of an optimal point is optimal. -/
theorem optimal_point_above {W : Variation A.M s} {C : Set A.X} {D : Set B.X}
    (hD : IsClosed D) (hm : MapsTo f C D) (hd : ∀ y, (C ∩ f ⁻¹' {y}).Finite)
    (hr : ∀ t ∈ C, V.pointOrbitRank (f t) = W.pointOrbitRank t)
    {x : A.X} (hx : x ∈ C) (ho : ZilberPink.point (f x) ∈ optima V.data.e (inside D)) :
    ZilberPink.point x ∈ optima W.data.e (inside C) := by
  refine ⟨singleton_subset_iff.mpr hx, fun Z hZ hlt => ?_⟩
  have ha := hf.domain_imageClosure_of_ranks B.smooth (Z := Z) (fun t ht => hr t (hZ ht))
  have he := hf.dimension_of_finite_fiberIn Z (fun y => (hd y).subset (inter_subset_inter_left _ hZ))
  have ht : ZilberPink.point (f x) < hf.imageClosure Z := by
    refine lt_of_le_of_ne (singleton_subset_iff.mpr (subset_closure ⟨x, hlt.le (mem_singleton x), rfl⟩)) ?_
    intro hh
    have hk := sdim_strictMono A.smooth.1 hlt
    rw [← he, ← hh, A.point_dim, B.point_dim] at hk
    exact lt_irrefl _ hk
  have hk := ho.2 _ (closure_minimal (image_subset_iff.mpr (hZ.trans hm)) hD) ht
  rw [V.source_defect_point, V.source_defect_sdim, hr x hx, ha, he] at hk
  rwa [W.source_defect_point, W.source_defect_sdim]

end
end ZilberPink.Coordinates.ProjectiveModel.RegularInCharts

/-!
## Finiteness with a restriction on the points

The section point lies on its member. A condition holding everywhere
on the member therefore passes to this point.
-/

namespace ZilberPink.Coordinates.RankSections
open Set
noncomputable section
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {R : Set B.X}

theorem finite_optima_in (h : ∀ Y : Subvariety B.X, (optimalPoints V Y ∩ R).Finite)
    (Y : Subvariety B.X) :
    (optima V.data.e (inside (Y : Set B.X)) ∩ inside R).Finite := by
  obtain ⟨F,hF,_,f,hi,hx⟩ := sections_exist V Y
  apply Set.Finite.of_finite_image _ (hi.mono (fun _ hw => relative_of_optimal hw.1))
  refine (hF.biUnion fun T _ => h T).subset ?_
  rintro x ⟨W,⟨hw,hr⟩,rfl⟩
  obtain ⟨T,hT,hs⟩ := hx W (relative_of_optimal hw)
  exact mem_iUnion₂.mpr ⟨T,hT,hs.optimal hw,hr hs.cut.mem_member⟩

theorem finite_atypical_in {z : B.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel B.smooth z Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg B.smooth))
    (h : ∀ Y : Subvariety B.X, (optimalPoints V Y ∩ R).Finite) :
    (maximalMembers (BKU.atypical V hg) ∩ inside R).Finite := by
  obtain ⟨F,hF,_,f,hi,hx⟩ := bku_sections V hg hl hp
  apply Set.Finite.of_finite_image _ (hi.mono inter_subset_left)
  refine (hF.biUnion fun T _ => h T).subset ?_
  rintro x ⟨W,⟨hw,hr⟩,rfl⟩
  obtain ⟨_,_,T,hT,hs,ht,_⟩ := hx W hw
  exact mem_iUnion₂.mpr ⟨T,hT,ht,hr hs.cut.mem_member⟩

end
end ZilberPink.Coordinates.RankSections

/-!
## Finiteness tests on modular invariants

The orbit ranks and modular invariants agree on the correspondence.
For the height application only the invariant values need to be algebraic.
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates ModelObj AffineLine Legendre Factors TriangleCusp
open private classes_of_values from ZilberPink.EllipticFieldCharts
noncomputable section

variable {B : ModelObj} {k r : ℕ}

/-- Transfer a restriction on the modular invariant tuple and orbit rank
from Legendre powers to any variation with the given rank presentation. -/
theorem finite_optimal_invariants (V : Variation B.M r) (U : Fin k → UpperCharts B.M)
    (hr : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (R : Vec k → ℤ → Prop)
    (h : ∀ Y : Subvariety (power k).X,
      {x | R (js (origin.slot line k) x) ((TriangleCusp.joint k).V.pointOrbitRank x) ∧
        point x ∈ optima (TriangleCusp.joint k).V.data.e (inside (Y : Set (power k).X))}.Finite)
    {A : Set B.X} (hA : IsClosed A) :
    {x | point x ∈ optima V.data.e (inside A) ∧ R (fun i => (U i).jValue x) (V.pointOrbitRank x)}.Finite := by
  let T := B.power line k
  let p := B.param line k
  let hp := B.param_regular line k
  let b := Classical.arbitrary origin.X
  let π := T.powerMap origin line (fun _ => b) (B.slot line k)
  have hπ : T.M.RegularInCharts (power k).M π :=
    T.regular_powerMap origin line (T.M.regular_const origin.M b) (B.slot_regular line k)
  let W := (TriangleCusp.joint k).V.pullback hπ
  let C := modularLifts U ∩ p ⁻¹' A
  have hc : IsClosed C := (isClosed_modularLifts U).inter (hA.preimage hp.continuous)
  have hd (x) : (C ∩ p ⁻¹' {x}).Finite :=
    (finite_modularLift U x).subset fun _ h => ⟨h.1.1, h.2⟩
  have hJ (t : T.X) (ht : t ∈ C) : (fun i => (U i).jValue (p t)) = js (origin.slot line k) (π t) := by
    funext i
    have hs : origin.slot line k i (π t) = B.slot line k i t := T.slot_powerMap origin line _ _ _ _
    rw [js, hs]
    exact ht.1 i
  have hr' (t : T.X) (ht : t ∈ C) : V.pointOrbitRank (p t) = W.pointOrbitRank t := by
    let x := p t
    let u := values (origin.slot line k) (π t)
    have he := classes_of_values (t := u) (fun i => (U i).pos x x ((U i).covers x))
      (fun i => coord_notMem _) (congrFun (hJ t ht))
    change V.pointOrbitRank x = (TriangleCusp.joint k).V.pointOrbitRank (π t)
    rw [hr x, he, rank_ordinary]
  let E := {x | R (js (origin.slot line k) x) ((TriangleCusp.joint k).V.pointOrbitRank x)}
  have hf := hπ.finite_optimal_points_over (TriangleCusp.joint k).V (E := E) h hc
  apply (hf.image p).subset
  rintro x ⟨ho, hx⟩
  obtain ⟨t, ht, rfl⟩ := exists_modularLift U x
  have ht' : t ∈ C := ⟨ht, ho.1 (mem_singleton _)⟩
  rw [hJ t ht', hr' t ht'] at hx
  exact ⟨t, ⟨hx, hp.optimal_point_above V hA (fun _ h => h.2) hd hr' ht' ho⟩, rfl⟩

private theorem finite_legendre (Y : Subvariety (power k).X) (H : ℝ) :
    {x | coordinateHeights (js (origin.slot line k) x) H ∧
      point x ∈ optima (TriangleCusp.joint k).V.data.e (inside (Y : Set (power k).X))}.Finite := by
  let U := fun j => usual.variation.pullback (origin.slot_regular line k j)
  have hU : ∀ j, (U j).IsElliptic := fun _ => ⟨rfl, Equiv.refl _, rfl⟩
  have he : ellipticSum hU = TriangleCusp.joint k := by
    unfold ellipticSum Factors.joint TriangleCusp.joint ModelObj.joint ModelObj.slotList
    rw [List.ofFn_eq_map]
    rfl
  have hf := finite_elliptic_optimal_bounded_height hU Y (k*(H+12))
  rw [he] at hf
  exact hf.subset fun _ hx => ⟨hx.2, projectiveHeight_of_invariants hx.1⟩

/-- One fixed presentation of the orbit ranks gives the height test on
the original model, even when the map of invariants has large fibers. -/
theorem finite_optimal_bounded_invariants (V : Variation B.M r) (U : Fin k → UpperCharts B.M)
    (hr : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    {A : Set B.X} (hA : IsClosed A) (H : ℝ) :
    {x | point x ∈ optima V.data.e (inside A) ∧ coordinateHeights (fun i => (U i).jValue x) H}.Finite :=
  finite_optimal_invariants V U hr (fun v _ => coordinateHeights v H) (fun Y => finite_legendre Y H) hA

/-- An elliptic sum has one such presentation for all closed inputs
and all height cutoffs. -/
theorem finite_elliptic_optimal_bounded_invariants {W : Fin k → Variation B.M 2}
    (h : ∀ i, (W i).IsElliptic) :
    ∃ U : Fin k → UpperCharts B.M,
      (∀ x, (ellipticSum h).V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard) ∧
      ∀ {A : Set B.X}, IsClosed A → ∀ H : ℝ,
        {x | point x ∈ optima (ellipticSum h).V.data.e (inside A) ∧
          coordinateHeights (fun i => (U i).jValue x) H}.Finite := by
  obtain ⟨U, hr⟩ := ellipticSum_presentation h B.smooth
  refine ⟨U, hr, ?_⟩
  intro A hA H
  exact finite_optimal_bounded_invariants _ U hr hA H

end
end ZilberPink.ConjugateCount

/-! ## Members with bounded modular invariants -/

namespace ZilberPink.ConjugateCount
open Set Coordinates Legendre.Factors
noncomputable section
variable {B : ModelObj} {r k : ℕ} (V : Variation B.M r) (U : Fin k → UpperCharts B.M)
    (hr : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
include hr

/-- The height test holds throughout each member. In particular it suffices
that the modular invariants be constant algebraic values of bounded height. -/
theorem finite_optima_bounded_invariants (Y : Subvariety B.X) (H : ℝ) :
    (optima V.data.e (inside (Y : Set B.X)) ∩
      inside {x | coordinateHeights (fun i => (U i).jValue x) H}).Finite :=
  RankSections.finite_optima_in (V := V)
    (fun T => finite_optimal_bounded_invariants V U hr T.isClosed H) Y

theorem finite_maximal_atypical_bounded_invariants {z : B.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel B.smooth z Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) (H : ℝ) :
    (maximalMembers (BKU.atypical V hg) ∩
      inside {x | coordinateHeights (fun i => (U i).jValue x) H}).Finite :=
  RankSections.finite_atypical_in hg hl hp
    (fun T => finite_optimal_bounded_invariants V U hr T.isClosed H)

end
end ZilberPink.ConjugateCount
