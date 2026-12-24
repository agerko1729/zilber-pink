import ZilberPink.BKUFrozenFinite
import ZilberPink.FilteredLie.Counting
import ZilberPink.FilteredLie.Ternary
import ZilberPink.SpinProductMoving
import ZilberPink.SpinProductPrincipal

/-!
# Fields of definition and finiteness criteria on complex curves
-/

/-!
## Curve criteria over a field of complex parameters

For a curve mapped into a principal open, the coefficients defining
the image may be transcendental. The degree in the counting argument
is relative to a single field containing those coefficients.
-/

namespace ZilberPink.Coordinates.Variation
open Set
noncomputable section
variable {C : ModelObj} {d r : ℕ} (V : Variation C.M r)

/-- Every conjugate of a tuple arising at a high loss has a
high-loss lift. The lift need not be unique. -/
def LossConjugates (K : IntermediateField ℚ ℂ) (f : C.X → Vec d) : Prop :=
  ∀ {x}, V.highOrbitLoss (B := C) x → ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ K, σ c = c) →
    ∃ y, σ ∘ f x = f y ∧ V.highOrbitLoss (B := C) y

theorem RationalLossWitnesses.lossConjugates {V : Variation C.M r} {K : IntermediateField ℚ ℂ}
    {f : C.X → Vec d} (h : V.RationalLossWitnesses (C := C) K f) :
    V.LossConjugates (C := C) K f := fun hx σ hs => h.conjugate hx σ hs

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.Variation.LossConjugates
open ConjugateCount Set
noncomputable section

variable {C : ModelObj} {d r : ℕ} {V : Variation C.M r} {f : C.X → Vec d}
    {K : IntermediateField ℚ ℂ} (h : V.LossConjugates (C := C) K f)
    (hd : sdim (whole C.X) ≤ 1)

include h hd

theorem algebraic_over {x : C.X} (hx : V.highOrbitLoss (B := C) x) (i : Fin d) :
    IsAlgebraic K (f x i) := by
  apply algebraic_of_countable_relative_orbit
  apply ((V.countable_curve_drops (A := C) hd).image (fun u => f u i)).mono
  rintro _ ⟨σ,hs,rfl⟩
  obtain ⟨y,he,hy⟩ := h hx σ hs
  rw [highOrbitLoss,V.domain_point] at hy
  exact ⟨y,⟨mem_univ _,by omega⟩,(congrFun he i).symm⟩

/-- No finiteness of the parameter fibers is needed. Once only
finitely many tuples remain, the cost bound gives a common cutoff. -/
theorem finiteOptima_iff_relative :
    V.FiniteOptima ↔ ∃ a k : ℕ, ∀ x, V.highOrbitLoss (B := C) x →
      V.lossCost (B := C) x ≤ a * relativeDegree K (f x)^k := by
  let L := {x | V.highOrbitLoss (B := C) x}
  have he : V.FiniteOptima ↔ L.Finite := by
    simpa only [L,highOrbitLoss,V.domain_point] using V.finiteOptima_iff_loss_two (B := C) hd
  rw [he]
  constructor
  · intro hg
    obtain ⟨a,ha⟩ := (hg.image (V.lossCost (B := C))).bddAbove
    exact ⟨a,0,fun x hx => by simpa only [pow_zero,mul_one] using ha ⟨x,hx,rfl⟩⟩
  rintro ⟨a,k,ha⟩
  have hs : (f '' L).Finite := by
    apply (V.finite_relative_orbits (C := C) K f hd a 1 1 k zero_lt_one zero_lt_one).subset
    rintro _ ⟨x,hx,rfl⟩
    have hv := h.algebraic_over hd hx
    refine ⟨hv,?_⟩
    have heq : V.smallConjugates (C := C) K f (a * (relativeDegree K (f x) : ℝ)^k) (f x) =
        relativeOrbit K (f x) := by
      refine Subset.antisymm (fun _ ht => ht.1) ?_
      intro u hu
      obtain ⟨σ,hσ,hu'⟩ := hu
      obtain ⟨y,hy,hh⟩ := h hx σ hσ
      have hu : u ∈ relativeOrbit K (f x) := ⟨σ,hσ,hu'⟩
      refine ⟨hu,y,hy.symm.trans hu',hh,?_⟩
      have hb := ha y hh
      rw [hy.symm.trans hu',relativeDegree_eq_of_mem hu] at hb
      exact_mod_cast hb
    rw [heq,ncard_relativeOrbit hv,one_mul,Real.rpow_one]
  obtain ⟨b,hb⟩ := (hs.image fun v => a * relativeDegree K v^k).bddAbove
  obtain ⟨_,_,ht⟩ := V.subpower_cost hd 1 zero_lt_one
  apply (ht (max 1 b) (le_max_left ..)).1.subset
  intro x hx
  have hh : V.lossCost (B := C) x ≤ b := (ha x hx).trans (hb ⟨_,⟨x,hx,rfl⟩,rfl⟩)
  exact ⟨hx,(Nat.cast_le.mpr hh).trans (le_max_right ..)⟩

end
end ZilberPink.Coordinates.Variation.LossConjugates

/-!
## A curve criterion using some of the conjugates

The test counts distinct conjugate parameters, even if there are
several ways to witness an orbit drop. The original point need
not have a small certificate.
-/

namespace ZilberPink.Coordinates.Descent
open AffinePrincipal Fuchsian.SpinSquare.Dimension ConjugateCount
noncomputable section
variable {r : ℕ} {p : PrimeChart.Pol 1} {hp : p ≠ 0}
    {V : Variation (obj p hp).M r} {z : (obj p hp).X}
    (D : V.MonodromySplit (obj p hp).smooth z)
local notation "U" => D.moving.variation

/-- It remains to bound the cost at sufficiently many conjugates.
All other hypotheses of the curve counting argument are proved here. -/
theorem ternary_curve_criterion (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (h : TernaryIdeals (A := obj p hp) D) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
      (U).RationalLossWitnesses (C := obj p hp) K coord ∧
      ((U).FiniteOptima ↔ ∃ (A δ ε : ℝ) (k : ℕ), 0 < δ ∧ 0 < ε ∧
        ∀ x, (U).highOrbitLoss (B := obj p hp) x →
          δ * (coordinateDegree (coord x) : ℝ)^ε ≤ ((U).favorableTuples (C := obj p hp) K coord A k (coord x)).ncard) := by
  obtain ⟨T,hT⟩ := zariski_rational_of_ternary D ha h
  obtain ⟨K,hK,_,_,hw⟩ := hT.number_field ha
  letI := hK
  have hd : sdim (whole (obj p hp).X) ≤ 1 := (dimension p hp).le
  have hi : Function.Injective (coord (p := p)) := by
    intro x y he
    simpa only [pointAt_coord] using congrArg (pointAt x) he
  exact ⟨K,hK,hw,Variation.finiteOptima_iff_favorable hd hi (fun _ hx => hw.algebraic hd hx)⟩

end
end ZilberPink.Coordinates.Descent

/-! Moving adjoints under a finite covering. The sheets and ternary factors may permute. -/

namespace ZilberPink.Coordinates.DirectImage.Charts

open Matrix Set Module Fuchsian SpinSquare Dimension Descent
open private SmallMaps SmallMaps.ternary from ZilberPink.FilteredLie.Gluing
noncomputable section

variable {A B : ModelObj} {q r : ℕ} {f : A.X → B.X} {hf : A.M.RegularInCharts B.M f}
    (C : Charts hf q) {V : Variation A.M r} {z : A.X} (D : V.MonodromySplit A.smooth z)

/-- At a point of maximal group dimension, the sheetwise ternary quotients
give a separating family of rational Lie maps on the induced monodromy Lie
algebra. Their images have dimension at most three. -/
theorem ternary_push_moving (h : TernaryIdeals (A := A) D) {y : B.X}
    (E : (C.push D.moving.variation).MonodromySplit B.smooth y) : TernaryIdeals (A := B) E := by
  let U := D.moving.variation
  let W := C.push U
  obtain ⟨x, _, hx⟩ := (W.group_isGreatest (whole B.X)).1
  obtain ⟨G⟩ := W.exists_monodromySplit_smooth B.smooth x
  suffices hs : SmallMaps (S := B) W x from (SmallMaps.ternary hs G).change_mark E
  let H := lieSpace (W.rational_algebraicMonodromy x)
  have hW := (W.polarized x x (W.covers x)).basis
  have hp : H ≤ W.pointLieSpace x := by
    intro X hX
    have ht : X ∈ lie (W.genericGroup x) := W.lie_algebraicMonodromy_le B.smooth x hX
    rw [W.genericGroup_eq_of_max B.smooth hx] at ht
    exact ht
  intro X hX hn
  obtain ⟨v,hv⟩ : ∃ v, X.mulVec v ≠ 0 := by
    by_contra! hh
    exact hn (Matrix.ext_iff_mulVec.mpr fun v => by rw [hh,zero_mulVec])
  obtain ⟨i,hi⟩ : ∃ i : Fin q, (projection (r := D.s) i).q.mulVec (X.mulVec v) ≠ 0 := by
    by_contra! hh
    apply hv
    refine slot_ext fun i => ?_
    have he := hh i
    rw [projection,MTQuotient.byIndex_mulVec] at he
    exact he
  let R := projection (r := D.s) i
  let o := C.center x i
  obtain ⟨n,P,hP⟩ := h.local_splittings
  obtain ⟨F,hF⟩ := hP o
  have hs := hF.self.1
  let u := R.q.mulVec (X.mulVec v)
  obtain ⟨j,hj⟩ : ∃ j, (P j).q.mulVec u ≠ 0 := by
    by_contra! hh
    apply hi
    change u = 0
    rw [← one_mulVec u, ← hs.total, sum_mulVec]
    simp only [← mulVec_mulVec,hh,mulVec_zero,Finset.sum_const_zero]
  let L := (P j).comp R
  have hc : R.Compatible 0 W.label (W.H x x) U.label (U.H o o) :=
    projection_compatible 0 U.label (fun i => U.H (C.center x i) (C.center x i))
      (fun i => (U.polarized _ _ (U.covers _)).basis) i
  have hL : L.Compatible 0 W.label (W.H x x) (F o j).label (F o j).H :=
    MTQuotient.Compatible.comp (hs.proj j) hc
  have hr {Y} (hy : Y ∈ H) : L.Respects Y := hL.respects_lie hW (hp hy)
  refine ⟨3,L.l, ?_, ?_, L.l_map, ?_⟩
  · intro he
    apply hj
    change (P j).q.mulVec (R.q.mulVec (X.mulVec v)) = 0
    rw [mulVec_mulVec, mulVec_mulVec, show (P j).q * R.q = L.q from rfl, hr hX, he,
      Matrix.zero_mul,zero_mulVec]
  · have ht : H.map L.l ≤ Joint.L (F o j).polarized := by
      rw [← show (W.pointLieSpace x).map L.l = Joint.L (F o j).polarized from
        hL.map_lieSpace hW (F o j).polarized.basis]
      exact Submodule.map_mono hp
    exact (Submodule.finrank_mono (ht.trans (Joint.lie_skew _))).trans (Joint.skew_bound (F o j).polarized)
  · intro Y hy Z hz
    rw [map_sub,L.l_mul (hr hy), L.l_mul (hr hz)]

/-- The marked sheet and the bracket of the moving adjoint recover the
original moving system from the pullback of the induced moving adjoint. -/
theorem quotient_push_moving (E : (C.push D.moving.variation).MonodromySplit B.smooth (f z)) :
    (E.moving.variation.pullback hf).LocalHodgeQuotient D.moving.variation := by
  let U := D.moving.variation
  let W := (C.push U).pullback hf
  obtain ⟨F,hF⟩ := W.exists_loopMap_of_injective U z
    (insertAt (C.mark z)) (insertAt_injective _) (fun γ => C.pi_mark U z (.fromPath (Path.Homotopic.Quotient.mk γ)))
  have hfin (y : B.X) : (f ⁻¹' {y}).Finite := by
    refine (finite_range (C.center y)).subset fun a ha => ?_
    change f a = y at ha
    rw [←ha]
    exact ⟨C.mark a, C.center_mark a⟩
  obtain ⟨K⟩ := W.exists_monodromySplit_smooth A.smooth z
  obtain ⟨L⟩ := U.exists_monodromySplit_smooth A.smooth z
  have he := (C.push U).pullback_monodromySpace hf C.cover hfin
  exact (E.moving_pullback_subobjects (hf := hf) K he).2.quotient.trans
    ((hF.moving_quotient K L).trans (D.moving_subobject L).quotient)

end
end ZilberPink.Coordinates.DirectImage.Charts

/-! Algebraic points on a curve and their normalized projective coordinates. -/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Function AffinePrincipal
noncomputable section

/-- In the projection domain the arithmetic orbit stays in one finite fiber.
Outside the domain it stays in the finite complement. -/
theorem CoverProjection.Arithmetic.algebraicPoint_of_project {A : ModelObj} {d : ℕ}
    {F : A.M.CoverProjection d} {hA : A.M.StableOverAlgebraics} (hF : F.Arithmetic hA)
    (hd : sdim (whole A.X) ≤ 1) (x : A.X)
    (h : ∀ u : F.sourceModel.X, u.val = x → ∀ i, IsAlgebraic ℚ (vec F.p (F.project u) i)) :
    A.M.AlgebraicPoint x := by
  by_cases hx : x ∈ F.U
  · let u : F.sourceModel.X := ⟨x,hx⟩
    let hB := stable F.p hF.1 F.ne_zero
    apply hF.source_stable.algebraicPoint_of_finite_orbit u
    apply (F.project_finite (F.project u)).subset
    rintro _ ⟨σ,rfl⟩
    change F.project (hF.source_stable.act σ u) = F.project u
    rw [hF.project_act hB]
    apply vec_injective F.p
    rw [vec_act F.p F.ne_zero]
    exact funext fun i => σ.fix (h u rfl i)
  obtain ⟨y,hy⟩ := F.nonempty
  have hc : F.Uᶜ.Finite := A.M.finite_proper_curve hd F.openU.isClosed_compl
    (subset_univ _) (fun ht => ht (mem_univ y) hy)
  apply hA.algebraicPoint_of_finite_orbit x
  apply hc.subset
  rintro _ ⟨σ,rfl⟩ he
  have ht := hF.2.2 σ.symm (hA.act σ x) he
  rw [hA.act_symm,(hA.act σ).symm_apply_apply] at ht
  exact hx ht

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

private def pivot (x : X) := Fin.find (fun i => M.rep x i ≠ 0) (Segre.exists_nonzero (M.nonzero x))

private theorem pivot_ne (x : X) : M.rep x (pivot M x) ≠ 0 :=
  Fin.find_spec (Segre.exists_nonzero (M.nonzero x))

/-- Divide the projective coordinates by the first nonzero coordinate. -/
def normalizedCoords (x : X) : Vec n := M.chart (pivot M x) x

theorem normalizedCoords_injective : Injective M.normalizedCoords := by
  intro x y h
  apply M.injective x y _ (div_ne_zero (pivot_ne M x) (pivot_ne M y))
  funext i
  change M.rep x i = (M.rep x (pivot M x) / M.rep y (pivot M y)) * M.rep y i
  rw [div_mul_eq_mul_div, eq_div_iff (pivot_ne M y), mul_comm (M.rep x (pivot M x))]
  exact (div_eq_div_iff (pivot_ne M x) (pivot_ne M y)).mp (congrFun h i)

theorem normalizedCoords_conjugate (σ : ℂ ≃+* ℂ) {x y : X} {c : ℂ} (hc : c ≠ 0)
    (he : M.rep y = c • (σ ∘ M.rep x)) : M.normalizedCoords y = σ ∘ M.normalizedCoords x := by
  have hj : pivot M y = pivot M x := Fin.find_congr' (by intro i; simp [he,hc])
  funext i
  simp only [normalizedCoords,chart,hj,he,comp_apply,Pi.smul_apply,smul_eq_mul,
    mul_div_mul_left _ _ hc,map_div₀]

theorem StableOverAlgebraics.normalizedCoords_algebraic {M : ProjectiveModel X n} (hM : M.StableOverAlgebraics)
    {x : X} (hx : M.AlgebraicPoint x) : ∀ i, IsAlgebraic ℚ (M.normalizedCoords x i) :=
  hM.chart_algebraic hx (pivot_ne M x)

end
end ZilberPink.Coordinates.ProjectiveModel

/-!
## Relative algebraicity above a finite projection

The monic relations of the affine coordinates require only finitely
many complex constants. On a curve the points outside the projection
domain require only finitely many additional constants.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set AffinePrincipal Descent
noncomputable section
variable {A : ModelObj} {d : ℕ} (F : A.M.CoverProjection d)

private theorem integral_eval (q : PrimeChart.Pol d) :
    ∃ S : Finset ℂ, ∀ K : IntermediateField ℚ ℂ, (∀ c ∈ S, c ∈ K) →
      ∀ v : Vec d, (∀ i, IsAlgebraic K (v i)) → IsIntegral K (MvPolynomial.eval v q) := by
  classical
  refine ⟨q.support.image (fun m => MvPolynomial.coeff m q), fun K h v hv => ?_⟩
  let L := algebraicClosure K ℂ
  apply IsAlgebraic.isIntegral
  rw [← mem_algebraicClosure_iff, MvPolynomial.eval_eq']
  refine L.sum_mem fun m hm => L.mul_mem ?_ (L.prod_mem fun i _ => ?_)
  · exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨_, h _ (Finset.mem_image_of_mem _ hm)⟩ : K))
  exact mem_algebraicClosure_iff.mpr ((hv i).isIntegral.pow _).isAlgebraic

private theorem algebraic_root {q : Polynomial (PrimeChart.Pol d)} (hq : q.Monic) :
    ∃ S : Finset ℂ, ∀ K : IntermediateField ℚ ℂ, (∀ c ∈ S, c ∈ K) →
      ∀ v : Vec d, (∀ i, IsAlgebraic K (v i)) → ∀ t, q.eval₂ (MvPolynomial.eval v) t = 0 →
        IsAlgebraic K t := by
  classical
  choose S hS using fun k => integral_eval (q.coeff k)
  refine ⟨q.support.biUnion S, fun K h v hv t ht => ?_⟩
  let p := q.map (MvPolynomial.eval v)
  have hm : p.Monic := hq.map _
  have he : p.eval t = 0 := (Polynomial.eval_map ..).trans ht
  have hn := Polynomial.natDegree_pos_of_eval₂_root hm.ne_zero (RingHom.id ℂ) he (fun _ h => h)
  apply IsIntegral.isAlgebraic
  apply IsIntegral.of_aeval_monic_of_isIntegral_coeff hm hn.ne'
  · rw [he]
    exact isIntegral_zero
  intro k
  rw [show p = q.map _ from rfl, Polynomial.coeff_map]
  by_cases hk : k ∈ q.support
  · exact hS k K (fun c hc => h c (Finset.mem_biUnion.mpr ⟨k, hk, hc⟩)) v hv
  rw [Polynomial.notMem_support_iff.mp hk, map_zero]
  exact isIntegral_zero

theorem relative_algebraic_on_source :
    ∃ S : Finset ℂ, ∀ K : IntermediateField ℚ ℂ, (∀ c ∈ S, c ∈ K) → ∀ u : F.sourceModel.X,
      (∀ i, IsAlgebraic K (coord (F.project u) i)) → ∀ i, IsAlgebraic K (A.M.normalizedCoords u.val i) := by
  classical
  choose q hq he using F.monic
  choose S hS using fun i => algebraic_root (hq i)
  refine ⟨Finset.univ.biUnion S, fun K h u hu => ?_⟩
  have hv : coord (F.project u) = (F.proj (F.liftPoint u)).val := congrArg Subtype.val (back_into ..)
  rw [hv] at hu
  have hj (i) : IsAlgebraic K (A.M.chart F.j u.val i) :=
    hS i K (fun c hc => h c (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩)) _ hu _ (he i (F.liftPoint u))
  have ha (k i) : IsAlgebraic K (A.M.chart k u.val i) := by
    rw [show A.M.chart k u.val i = A.M.chart F.j u.val i / A.M.chart F.j u.val k from
      (div_div_div_cancel_right₀ (F.coord_ne u.val u.property) _ _).symm]
    exact mem_algebraicClosure_iff.mp ((algebraicClosure K ℂ).div_mem
      (mem_algebraicClosure_iff.mpr (hj i)) (mem_algebraicClosure_iff.mpr (hj k)))
  exact ha _

theorem relative_algebraic_of_project (hd : sdim (whole A.X) ≤ 1) :
    ∃ S : Finset ℂ, ∀ K : IntermediateField ℚ ℂ, (∀ c ∈ S, c ∈ K) → ∀ x : A.X,
      (∀ u : F.sourceModel.X, u.val = x → ∀ i, IsAlgebraic K (coord (F.project u) i)) →
      ∀ i, IsAlgebraic K (A.M.normalizedCoords x i) := by
  classical
  obtain ⟨S, hS⟩ := F.relative_algebraic_on_source
  obtain ⟨y, hy⟩ := F.nonempty
  have hc : F.Uᶜ.Finite := A.M.finite_proper_curve hd F.openU.isClosed_compl
    (subset_univ _) (fun ht => ht (mem_univ y) hy)
  have hf := hc.biUnion (fun x _ => finite_range (A.M.normalizedCoords x))
  refine ⟨S ∪ hf.toFinset, fun K h x hx i => ?_⟩
  by_cases hu : x ∈ F.U
  · exact hS K (fun c hc => h c (Finset.mem_union_left _ hc)) ⟨x, hu⟩ (hx _ rfl) i
  have ht := h _ (Finset.mem_union_right S (hf.mem_toFinset.mpr
    (mem_iUnion₂.mpr ⟨x, hu, mem_range_self i⟩)))
  exact isAlgebraic_algebraMap (⟨_, ht⟩ : K)

end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection

/-! Finite projections and the orbit loss of a variation with a fixed part. -/

namespace ZilberPink.Coordinates
open Set Fuchsian.SpinSquare.Dimension WeightedVariation
noncomputable section
variable {A : ModelObj} {d r : ℕ} {V : Variation A.M r} {z : A.X}

/-- One sample per kernel suffices. At a given point the same sample
works for every pair of nested subvarieties through that point. -/
theorem Variation.MonodromySplit.frozen_increments_on (D : V.MonodromySplit A.smooth z)
    (L : Set A.X) :
    ∃ C : Finset A.X, (↑C : Set A.X) ⊆ L ∧ ∀ x ∈ L, ∃ u ∈ C, ∀ Y Z : Subvariety A.X, x ∈ (Y : Set A.X) → Y ≤ Z →
      V.data.a Z - V.data.a Y ≤
        (D.moving.variation.frozenPair u).data.a Z - (D.moving.variation.frozenPair u).data.a Y := by
  let U := D.moving.weighted
  let C := D.fixed.weighted
  let I := FrozenOne.kernel C U z '' L
  letI : Finite I := ((FrozenOne.kernel_finite C U z).subset (image_subset_range _ _)).to_subtype
  choose f hmem hf using fun i : I => i.property
  refine ⟨(finite_range f).toFinset, ?_, fun x hL => ?_⟩
  · rw [(finite_range f).coe_toFinset]
    exact range_subset_iff.mpr hmem
  let i : I := ⟨_, mem_image_of_mem _ hL⟩
  refine ⟨f i, (finite_range f).mem_toFinset.mpr (mem_range_self i), fun Y Z hx hy => ?_⟩
  have he : FrozenOne.kernel C U z (f i) ≤ FrozenOne.kernel C U z x := (hf i).le
  have hY := FrozenOne.rank_eq C U z he hx
  have hZ := FrozenOne.rank_eq C U z he (hy hx)
  have ht := (FrozenOne.triple_representation C U z D.zero (f i)).increment A.smooth hy
  rw [←D.orbit Z, ←D.orbit Y]
  change (U.plus C).V.data.a Z - (U.plus C).V.data.a Y ≤
    (FrozenOne.pair U (f i)).V.data.a Z - (FrozenOne.pair U (f i)).V.data.a Y
  omega

namespace ProjectiveModel.CoverProjection
variable {D : V.MonodromySplit A.smooth z} (F : A.M.CoverProjection d)

theorem ternary_quotient (h : TernaryIdeals (A := A) D) {u : F.sourceModel.X}
    (D' : (V.pullback F.sourcePiece.regular).MonodromySplit F.sourceModel.smooth u) :
    ∃ (s : ℕ) (W : Variation F.targetModel.M s)
      (E : W.MonodromySplit F.targetModel.smooth (F.project u)),
      TernaryIdeals (A := F.targetModel) E ∧
      (E.moving.variation.pullback F.project_regular).LocalHodgeQuotient D'.moving.variation := by
  have hd : DenseRange F.sourcePiece.val := dense_iff_closure_eq.mpr F.sourcePiece.closure_range
  have ht : TernaryIdeals (A := F.sourceModel) D' :=
    (TernaryIdeals.iff_of_finite_index (A := A) (B := F.sourceModel) F.sourcePiece.regular
      (V.pullback_monodromy_relIndex_of_dense (A := F.sourceModel) (B := A)
        F.sourcePiece.regular hd u) D').mp h
  obtain ⟨q,⟨C⟩⟩ := F.project_regular.exists_directImageCharts F.project_cover
    (F.targetModel.M.point (F.project u)) (F.project_finite _)
  let W := C.push D'.moving.variation
  obtain ⟨E⟩ := W.exists_monodromySplit_smooth F.targetModel.smooth (F.project u)
  exact ⟨_,W,E,C.ternary_push_moving (B := F.targetModel) D' ht E,
    C.quotient_push_moving (A := F.sourceModel) (B := F.targetModel) D' E⟩

/-- For each marked point the same frozen fiber works for all
nested pairs through it. Choose the samples over the given set of
points, for example over those defined over the algebraic numbers. -/
theorem ternary_frozen_family (h : TernaryIdeals (A := A) D) (L : Set F.sourceModel.X) :
    ∃ (s : ℕ) (W : Variation F.targetModel.M s) (y : F.targetModel.X)
      (E : W.MonodromySplit F.targetModel.smooth y) (C : Finset F.targetModel.X),
      TernaryIdeals (A := F.targetModel) E ∧ (↑C : Set F.targetModel.X) ⊆ F.project '' L ∧
      ∀ x ∈ L, ∃ c ∈ C, ∀ Y Z : Subvariety F.sourceModel.X, x ∈ (Y : Set F.sourceModel.X) → Y ≤ Z →
        (V.pullback F.sourcePiece.regular).data.a Z - (V.pullback F.sourcePiece.regular).data.a Y ≤
          ((E.moving.variation.frozenPair c).pullback F.project_regular).data.a Z -
            ((E.moving.variation.frozenPair c).pullback F.project_regular).data.a Y := by
  classical
  let U : Variation F.sourceModel.M r := V.pullback F.sourcePiece.regular
  obtain ⟨D'⟩ := U.exists_monodromySplit_smooth F.sourceModel.smooth (Classical.arbitrary F.sourceModel.X)
  obtain ⟨s, W, E, hE, hq⟩ := F.ternary_quotient h D'
  obtain ⟨S, hL, hS⟩ := D'.frozen_increments_on (A := F.sourceModel) L
  refine ⟨s, W, _, E, S.image F.project, hE, ?_, fun x hx => ?_⟩
  · rw [Finset.coe_image]
    exact image_mono hL
  obtain ⟨u, hu, hl⟩ := hS x hx
  refine ⟨F.project u, Finset.mem_image_of_mem _ hu, fun Y Z hy hz => ?_⟩
  let B := E.moving.variation.frozenPair (F.project u)
  let T := pullback F.project_regular E.moving.weighted
  have ht : (B.pullback F.project_regular).LocalHodgeQuotient (D'.moving.variation.frozenPair u) :=
    quotient_plus (W := T) (W' := D'.moving.weighted)
      (quotient_freeze (V := T) (U := D'.moving.weighted) hq u) hq
  refine (hl Y Z hy hz).trans ?_
  have hi := ht.increment F.sourceModel.smooth hz
  change _ ≤ (B.pullback F.project_regular).data.a Z - (B.pullback F.project_regular).data.a Y
  omega

/-- A single induced system with finitely many auxiliary fibers dominates
every source orbit loss on the projection domain. The fibers may be complex. -/
theorem ternary_frozen_loss (h : TernaryIdeals (A := A) D) :
    ∃ (s : ℕ) (W : Variation F.targetModel.M s) (y : F.targetModel.X)
      (E : W.MonodromySplit F.targetModel.smooth y) (C : Finset F.targetModel.X),
      TernaryIdeals (A := F.targetModel) E ∧ ∀ x : F.sourceModel.X, ∃ c ∈ C,
        V.data.a (whole A.X) - V.pointOrbitRank x.val ≤
          (E.moving.variation.frozenPair c).data.a (whole F.targetModel.X) -
            (E.moving.variation.frozenPair c).pointOrbitRank (F.project x) := by
  obtain ⟨s, W, y, E, C, hE, _, hC⟩ := F.ternary_frozen_family h univ
  refine ⟨s, W, y, E, C, hE, fun x => ?_⟩
  obtain ⟨c, hc, hl⟩ := hC x (mem_univ x)
  refine ⟨c, hc, ?_⟩
  let U : Variation F.sourceModel.M r := V.pullback F.sourcePiece.regular
  let B := E.moving.variation.frozenPair c
  letI := F.sourceModel.M.t1
  have h₁ := hl (ZilberPink.point x) _ rfl (le_whole _)
  have he : U.data.a (whole F.sourceModel.X) = V.data.a (whole A.X) :=
    (V.pullback_ranks F.sourcePiece.regular A.smooth _).2.trans (congrArg V.data.a F.sourcePiece.image_of_whole)
  change U.data.a (whole _) - U.data.a (ZilberPink.point x) ≤
    (B.pullback F.project_regular).data.a (whole _) - (B.pullback F.project_regular).data.a (ZilberPink.point x) at h₁
  rw [U.domain_point, Variation.domain_point, he,
    Variation.pullback_pointOrbitRank, (B.pullback_ranks F.project_regular F.targetModel.smooth _).2,
    F.project_regular.imageClosure_whole F.project_surjective.denseRange] at h₁
  exact h₁

end ProjectiveModel.CoverProjection
end
end ZilberPink.Coordinates

/-!
## Comparing simultaneously with every frozen fiber

Work on the external square before restricting one of the
coordinates. Both copies then contribute their full monodromy.
-/

namespace ZilberPink.Coordinates.Descent
open AffinePrincipal SpinProduct Set
noncomputable section
variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {V : Variation (obj p hp).M r}

/-- The two points may both move under the field automorphism. -/
theorem frozen_ranks (h : FullTernary (A := obj p hp) V) :
    ∃ S : Finset ℂ, ∀ K : IntermediateField ℚ ℂ, (∀ c ∈ S, c ∈ K) →
      ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ K, σ c = c) → ∀ x x' y y' : part p,
        σ ∘ coord x = coord x' → σ ∘ coord y = coord y' →
        (V.frozenPair y).pointOrbitRank x = (V.frozenPair y').pointOrbitRank x' := by
  let A := (obj p hp).product (obj p hp)
  let H := productIso p p hp hp
  let W := (V.productSum V rfl).pullback H.inverse
  obtain ⟨z,D,ht,hm⟩ := (h.external h rfl).pull_iso H
  obtain ⟨S,hS⟩ := ternary_jet_comparisons D ht
  refine ⟨S,fun K hK σ hσ x x' y y' hx hy => ?_⟩
  let e : A.X := ⟨x,y⟩
  let e' : A.X := ⟨x',y'⟩
  have he : σ ∘ coord (H.map e) = coord (H.map e') := by
    change σ ∘ vec _ (join p p e) = vec _ (join p p e')
    rw [vec_join,vec_join]
    change σ ∘ Fin.append (coord x) (coord y) = Fin.append (coord x') (coord y')
    rw [←hx,←hy]
    funext i
    induction i using Fin.addCases <;> simp only [Function.comp_apply,Fin.append_left,Fin.append_right]
  have hh (a : A.X) : D.moving.variation.pointOrbitRank (H.map a) =
      (V.frozenPair a.snd).pointOrbitRank a.fst := by
    have hq := congrFun (hm.moving_orbit D) (ZilberPink.point (H.map a))
    rw [Variation.domain_point,Variation.domain_point] at hq
    change _ = W.pointOrbitRank (H.map a) at hq
    unfold W at hq
    rw [Variation.pullback_pointOrbitRank,H.map.symm_apply_apply] at hq
    exact hq
  exact (hh e).symm.trans (((hS K hK).rank_eq hσ he).trans (hh e'))

end
end ZilberPink.Coordinates.Descent

namespace ZilberPink.Coordinates.Descent
open AffinePrincipal SpinProduct ConjugateCount Set
noncomputable section
variable {r : ℕ} {p : PrimeChart.Pol 1} {hp : p ≠ 0} {V : Variation (obj p hp).M r}

private theorem frozen_conjugates (h : FullTernary (A := obj p hp) V) :
    ∃ S : Finset ℂ, ∀ K : IntermediateField ℚ ℂ, (∀ c ∈ S, c ∈ K) →
      ∀ u : part p, (∀ i, coord u i ∈ K) → ∀ (x : part p) (σ : ℂ ≃+* ℂ), (∀ c ∈ K, σ c = c) →
        ∃ y : part p, σ ∘ coord x = coord y ∧
          (V.frozenPair u).pointOrbitRank x = (V.frozenPair u).pointOrbitRank y := by
  classical
  obtain ⟨S, hS⟩ := frozen_ranks h
  obtain ⟨A, hA⟩ := finite_parameters_image (A := obj p hp) (obj p hp).M.regular_id
  refine ⟨S ∪ A, fun K hK u hu x σ hσ => ?_⟩
  obtain ⟨y, hy⟩ := hA σ (fun c hc => hσ c (hK c (Finset.mem_union_right _ hc))) x
  exact ⟨y, hy, hS K (fun c hc => hK c (Finset.mem_union_left _ hc)) σ hσ x y u u hy
    (funext fun j => hσ _ (hu j))⟩

/-- One parameter set controls every strict orbit drop of a frozen
pair when the frozen coordinate belongs to the enlarged field. -/
theorem frozen_algebraic (h : FullTernary (A := obj p hp) V) :
    ∃ S : Finset ℂ, ∀ K : IntermediateField ℚ ℂ, (∀ c ∈ S, c ∈ K) →
      ∀ u : part p, (∀ i, coord u i ∈ K) → ∀ x : part p,
        (V.frozenPair u).pointOrbitRank x < (V.frozenPair u).data.a (whole (obj p hp).X) →
          ∀ i, IsAlgebraic K (coord x i) := by
  obtain ⟨S, hS⟩ := frozen_conjugates h
  refine ⟨S, fun K hK u hu x hx i => ?_⟩
  let W := V.frozenPair u
  apply algebraic_of_countable_relative_orbit
  apply ((W.countable_curve_drops (A := obj p hp) (dimension p hp).le).image (fun t => coord t i)).mono
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨y, hy, he⟩ := hS K hK u hu x σ hσ
  exact ⟨y, ⟨mem_univ _, he.symm.trans_lt hx⟩, (congrFun hy i).symm⟩

/-- The coefficient field contains the frozen coordinate. The
polynomial bound may depend on the field and the frozen point. -/
theorem frozen_criterion (h : FullTernary (A := obj p hp) V) :
    ∃ S : Finset ℂ, ∀ K : IntermediateField ℚ ℂ, (∀ c ∈ S, c ∈ K) →
      ∀ u : part p, (∀ i, coord u i ∈ K) →
        ((V.frozenPair u).FiniteOptima ↔ ∃ a k : ℕ, ∀ x, (V.frozenPair u).highOrbitLoss (B := obj p hp) x →
          (V.frozenPair u).lossCost (B := obj p hp) x ≤ a * relativeDegree K (coord x)^k) := by
  obtain ⟨S, hS⟩ := frozen_conjugates h
  refine ⟨S, fun K hK u hu => ?_⟩
  have hc : (V.frozenPair u).LossConjugates (C := obj p hp) K coord := by
    intro x hx σ hσ
    obtain ⟨y, hy, he⟩ := hS K hK u hu x σ hσ
    refine ⟨y, hy, ?_⟩
    rw [Variation.highOrbitLoss, Variation.domain_point] at hx ⊢
    rwa [← he]
  exact hc.finiteOptima_iff_relative (dimension p hp).le

end
end ZilberPink.Coordinates.Descent

/-!
## A field for orbit losses on an arbitrary complex curve

Monodromy may contribute less than the generic Hodge orbit
dimension. Finitely many frozen fibers account for any extra
losses. Their coordinates may enlarge the coefficient field.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection
open Set
noncomputable section

variable {A : ModelObj} {d r : ℕ} {V : Variation A.M r} (F : A.M.CoverProjection d)

theorem finiteOptima_curve_of_losses (hd : sdim (whole A.X) ≤ 1)
    {ι : Type*} (C : Finset ι) {s : ℕ} (W : ι → Variation F.targetModel.M s)
    (h : ∀ x : F.sourceModel.X, ∃ i ∈ C,
      V.data.a (whole A.X) - V.pointOrbitRank x.val ≤
        (W i).data.a (whole F.targetModel.X) - (W i).pointOrbitRank (F.project x))
    (hw : ∀ i ∈ C, (W i).FiniteOptima) : V.FiniteOptima := by
  have ht := (F.project_dimension.trans F.source_dimension).le.trans hd
  let H := fun i => {x | (W i).pointOrbitRank x + 2 ≤ (W i).data.a (whole F.targetModel.X)}
  have hl : (⋃ i ∈ C, H i).Finite := C.finite_toSet.biUnion (fun i hi =>
    ((W i).finiteOptima_iff_loss_two (B := F.targetModel) ht).mp (hw i hi))
  have ho : F.Uᶜ.Finite := by
    let x := Classical.arbitrary F.sourceModel.X
    exact A.M.finite_proper_curve hd F.openU.isClosed_compl (subset_univ _)
      (fun he => he (mem_univ x.val) x.property)
  apply (V.finiteOptima_iff_loss_two (B := A) hd).mpr
  apply (ho.union ((hl.preimage' (fun y _ => F.project_finite y)).image
    (fun u : F.sourceModel.X => u.val))).subset
  intro x hx
  by_cases hu : x ∈ F.U
  · let u : F.sourceModel.X := ⟨x,hu⟩
    refine .inr ⟨u,?_,rfl⟩
    obtain ⟨i,hi,hh⟩ := h u
    refine mem_iUnion₂.mpr ⟨i,hi,?_⟩
    change V.pointOrbitRank u.val + 2 ≤ V.data.a _ at hx
    change (W i).pointOrbitRank (F.project u) + 2 ≤ (W i).data.a _
    omega
  exact .inl hu

end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection

namespace ZilberPink.Coordinates.Variation
open Set Fuchsian.SpinSquare.Dimension ConjugateCount
noncomputable section
variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X} {D : V.MonodromySplit A.smooth z}

/-- A finite family of tests on one punctured affine line
suffices for finiteness. The center of a test may be transcendental. -/
theorem complex_curve_reduction (hd : sdim (whole A.X) = 1) (h : TernaryIdeals (A := A) D) :
    ∃ (F : A.M.CoverProjection 1) (s : ℕ) (U : Variation F.targetModel.M s) (C : Finset F.targetModel.X),
      SpinProduct.FullTernary (A := F.targetModel) U ∧
      (∀ x : F.sourceModel.X, ∃ c ∈ C, V.data.a (whole A.X) - V.pointOrbitRank x.val ≤
        (U.frozenPair c).data.a (whole F.targetModel.X) - (U.frozenPair c).pointOrbitRank (F.project x)) ∧
      ((∀ c ∈ C, (U.frozenPair c).FiniteOptima) → V.FiniteOptima) := by
  classical
  obtain ⟨d,⟨F⟩⟩ := A.M.exists_coverProjection
  have he : d = 1 := by
    have hh := (AffinePrincipal.dimension F.p F.ne_zero).symm.trans
      ((F.project_dimension.trans F.source_dimension).trans hd)
    exact_mod_cast hh
  subst d
  obtain ⟨s,W,y,E,C,ht,hl⟩ := F.ternary_frozen_loss h
  exact ⟨F,_,E.moving.variation,C,SpinProduct.full_moving (A := F.targetModel) ht,hl,
    F.finiteOptima_curve_of_losses hd.le C E.moving.variation.frozenPair hl⟩

/-- Every strict orbit drop is algebraic over a single finitely
generated subfield of ℂ. There is no arithmeticity assumption
on the curve and no restriction on the fixed part. -/
theorem ternary_curve_field (hd : sdim (whole A.X) = 1) (h : TernaryIdeals (A := A) D) :
    ∃ S : Finset ℂ, ∀ K : IntermediateField ℚ ℂ, (∀ c ∈ S, c ∈ K) →
      ∀ x, V.pointOrbitRank x < V.data.a (whole A.X) →
        ∀ i, IsAlgebraic K (A.M.normalizedCoords x i) := by
  classical
  obtain ⟨F,s,U,C,ht,hl,_⟩ := complex_curve_reduction hd h
  obtain ⟨S,hS⟩ := Descent.frozen_algebraic ht
  obtain ⟨T,hT⟩ := F.relative_algebraic_of_project hd.le
  let P := C.biUnion (fun c => Finset.univ.image (Descent.coord c))
  refine ⟨T ∪ S ∪ P,fun K hK x hx => ?_⟩
  apply hT K (fun c hc => hK c (by simp [hc])) x
  intro u hu
  obtain ⟨c,hc,hh⟩ := hl u
  rw [hu] at hh
  have hP (i) : Descent.coord c i ∈ K := hK _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩))
  have he : (U.frozenPair c).pointOrbitRank (F.project u) <
      (U.frozenPair c).data.a (whole F.targetModel.X) := by omega
  exact hS K (fun a ha => hK a (by simp [ha])) c hP (F.project u) he

/-- Distinct conjugates are counted over a field containing the
input parameters. The assertion that sufficiently many of them
have small certificates is open. -/
theorem complex_ternary_criterion (hd : sdim (whole A.X) = 1) (h : TernaryIdeals (A := A) D) :
    ∃ S : Finset ℂ, ∀ K : IntermediateField ℚ ℂ, (∀ c ∈ S, c ∈ K) →
      (V.FiniteOptima ↔ ∃ (a δ ε : ℝ) (k : ℕ), 0 < δ ∧ 0 < ε ∧ ∀ x, V.highOrbitLoss (B := A) x →
        let d : ℝ := relativeDegree K (A.M.normalizedCoords x)
        δ * d^ε ≤ (V.smallConjugates (C := A) K A.M.normalizedCoords (a * d^k) (A.M.normalizedCoords x)).ncard) := by
  obtain ⟨S,hS⟩ := ternary_curve_field hd h
  refine ⟨S,fun K hK => finiteOptima_iff_many_relative hd.le A.M.normalizedCoords_injective ?_⟩
  intro x hx
  rw [highOrbitLoss,V.domain_point] at hx
  exact hS K hK x (by omega)

end
end ZilberPink.Coordinates.Variation

/-!
## Reduction of an arithmetic curve to a punctured affine line
-/

namespace ZilberPink.Coordinates
open Set Fuchsian.SpinSquare.Dimension
noncomputable section

variable {A B : ModelObj} {d r : ℕ} {V : Variation A.M r} {z : A.X}
    {D : V.MonodromySplit A.smooth z}

namespace ProjectiveModel.CoverProjection

variable (F : A.M.CoverProjection d)

/-- A single induced moving system on the projection target bounds
every source orbit loss from above on the dense open. -/
theorem ternary_loss (h : TernaryIdeals (A := A) D) (hm : V.OrbitFromMonodromy) :
    ∃ (s : ℕ) (W : Variation F.targetModel.M s) (y : F.targetModel.X)
      (E : W.MonodromySplit F.targetModel.smooth y),
      TernaryIdeals (A := F.targetModel) E ∧ ∀ x : F.sourceModel.X,
        V.data.a (whole A.X) - V.pointOrbitRank x.val ≤
          E.moving.variation.data.a (whole F.targetModel.X) -
            E.moving.variation.pointOrbitRank (F.project x) := by
  let U : Variation F.sourceModel.M r := V.pullback F.sourcePiece.regular
  have hd : DenseRange F.sourcePiece.val := dense_iff_closure_eq.mpr F.sourcePiece.closure_range
  let u := Classical.arbitrary F.sourceModel.X
  obtain ⟨D'⟩ := U.exists_monodromySplit_smooth F.sourceModel.smooth u
  obtain ⟨_,W,E,ht,hq⟩ := F.ternary_quotient h D'
  refine ⟨_,W,_,E,ht,fun x => ?_⟩
  letI := F.sourceModel.M.t1
  have he : D'.moving.variation.data.a (whole F.sourceModel.X) = V.data.a (whole A.X) := by
    rw [←D'.orbitRank_at u,←hm.at_point (B := A) u.val]
    unfold U Variation.monodromyOrbitRank
    rw [V.pullback_monodromy_lie_of_dense (A := F.sourceModel) (B := A) F.sourcePiece.regular hd u]
    rfl
  have hx := (U.endSubsystem_representation F.sourceModel.smooth u D'.moving).orbit_le (ZilberPink.point x)
  rw [Variation.domain_point,Variation.domain_point] at hx
  change D'.moving.variation.pointOrbitRank x ≤ V.pointOrbitRank x.val at hx
  have hh := (show (E.moving.variation.pullback F.project_regular).LocalHodgeQuotient
    D'.moving.variation from hq).increment
    F.sourceModel.smooth (le_whole (ZilberPink.point x))
  rw [Variation.domain_point,Variation.domain_point,Variation.pullback_pointOrbitRank,he,
    (E.moving.variation.pullback_ranks F.project_regular F.targetModel.smooth _).2,
    F.project_regular.imageClosure_whole F.project_surjective.denseRange] at hh
  omega

end ProjectiveModel.CoverProjection
namespace Descent.ZariskiPresentation.RationalTransport
open AffinePrincipal
variable {p : PrimeChart.Pol 1} {hp : p ≠ 0} {W : Variation (obj p hp).M r}
    {J : PlaneVariation.Operation r} {T : ZariskiPresentation (hp := hp) W J}

/-- Countability suffices for algebraicity even when the loss is only one. -/
theorem algebraic_of_drop (h : T.RationalTransport)
    (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (x : part p) (hx : W.pointOrbitRank x < W.data.a (whole (obj p hp).X)) :
    ∀ i, IsAlgebraic ℚ (coord x i) := by
  obtain ⟨K,hK,ht,_⟩ := h.number_field ha
  letI := hK
  intro i
  apply W.algebraic_of_curve_drops (A := obj p hp) (dimension p hp).le (fun u => coord u i)
  intro σ
  obtain ⟨hs,hy⟩ := ht σ.toRingEquiv (fun c hc =>
    σ.fix ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨c,hc⟩ : K)).algHom K.val))
  obtain ⟨y,he⟩ := hy x
  exact ⟨y,mem_univ _,(congrFun he i).symm,(h.rank_eq hs he).symm.trans_lt hx⟩

end Descent.ZariskiPresentation.RationalTransport

namespace Variation

/-- One arithmetic projection reduces the curve problem to one moving
adjoint on the punctured affine line. No descent of an individual sheet
or comparison of the original fixed part is assumed. -/
theorem ternary_curve_reduction (hA : A.M.StableOverAlgebraics)
    (hd : sdim (whole A.X) = 1)
    (h : TernaryIdeals (A := A) D) (hm : V.OrbitFromMonodromy) :
    ∃ (F : A.M.CoverProjection 1) (s : ℕ) (W : Variation F.targetModel.M s)
      (y : F.targetModel.X) (E : W.MonodromySplit F.targetModel.smooth y),
      F.Arithmetic hA ∧ TernaryIdeals (A := F.targetModel) E ∧
      (∀ x : F.sourceModel.X, V.data.a (whole A.X) - V.pointOrbitRank x.val ≤
         E.moving.variation.data.a (whole F.targetModel.X) -
           E.moving.variation.pointOrbitRank (F.project x)) ∧
      (E.moving.variation.FiniteOptima → V.FiniteOptima) := by
  obtain ⟨d,F,hF⟩ := hA.exists_coverProjection
  have he : d = 1 := by
    have hh := (AffinePrincipal.dimension F.p F.ne_zero).symm.trans
      ((F.project_dimension.trans F.source_dimension).trans hd)
    exact_mod_cast hh
  subst d
  obtain ⟨s,W,y,E,he,hh⟩ := F.ternary_loss h hm
  exact ⟨F,s,W,y,E,hF,he,hh,fun hv =>
    F.finiteOptima_curve_of_losses hd.le {0} (fun _ : ℕ => E.moving.variation)
      (fun x => ⟨0,Finset.mem_singleton_self _,hh x⟩) (fun _ _ => hv)⟩

/-- All strict orbit losses are algebraic. This includes the points
omitted by the finite projection. -/
theorem algebraicPoint_of_ternary_drop (hA : A.M.StableOverAlgebraics)
    (hd : sdim (whole A.X) = 1)
    (h : TernaryIdeals (A := A) D) (hm : V.OrbitFromMonodromy)
    {x : A.X} (hx : V.pointOrbitRank x < V.data.a (whole A.X)) : A.M.AlgebraicPoint x := by
  obtain ⟨F,s,W,y,E,hF,he,hl,_⟩ := ternary_curve_reduction hA hd h hm
  obtain ⟨T,ht⟩ := Descent.zariski_rational_of_ternary E hF.1 he
  apply hF.algebraicPoint_of_project (A := A) hd.le x
  intro u hu
  have hi := hl u
  rw [hu] at hi
  have hh : E.moving.variation.pointOrbitRank (F.project u) <
      E.moving.variation.data.a (whole F.targetModel.X) := by omega
  exact ht.algebraic_of_drop hF.1 (F.project u) hh

open ConjugateCount ProjectiveModel

theorem degree_normalizedCoords (x : A.X) :
    coordinateDegree (A.M.normalizedCoords x) = projectiveDegree A x :=
  (projectiveDegree_eq_chart x (pivot_ne A.M x)).symm

/-- A test in the coordinates of the original curve, with no assumption
about the action on its individual sheets. The lower bound on the number
of conjugates admitting small certificates remains open. -/
theorem ternary_criterion_on_curve (hA : A.M.StableOverAlgebraics)
    (hd : sdim (whole A.X) = 1)
    (h : TernaryIdeals (A := A) D) (hm : V.OrbitFromMonodromy) (K : IntermediateField ℚ ℂ) :
    V.FiniteOptima ↔ ∃ (a δ ε : ℝ) (k : ℕ), 0 < δ ∧ 0 < ε ∧
      ∀ x, V.highOrbitLoss (B := A) x →
        δ * (projectiveDegree A x : ℝ)^ε ≤
          (V.favorableTuples (C := A) K A.M.normalizedCoords a k (A.M.normalizedCoords x)).ncard := by
  simp only [←degree_normalizedCoords]
  apply finiteOptima_iff_favorable hd.le A.M.normalizedCoords_injective
  intro x hx
  rw [highOrbitLoss,V.domain_point] at hx
  exact hA.normalizedCoords_algebraic (algebraicPoint_of_ternary_drop hA hd h hm (x := x) (by omega))

end Variation

end
end ZilberPink.Coordinates

namespace ZilberPink.Coordinates.BKU
open Set DomainQuotient

/-- At each domain level with a proper period map, both period-image
tests together give an equivalent finiteness criterion on a curve. -/
theorem finiteOptima_iff_atypical_curve {B : ModelObj} {r : ℕ} (V : Variation B.M r)
    {z : B.X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel B.smooth z Γ) (hp : IsProperMap (V.hodgePeriodMap hg B.smooth))
    (hd : sdim (whole B.X) ≤ 1) :
    V.FiniteOptima ↔ FiniteLocus (atypical V hg) ∧ ZilberPink.locus (atypical V hg) ≠ univ := by
  rw [atypical_eq V hg B.smooth hl hp,V.atypicalBySheaf_eq,V.atypicalByDimension_eq B.smooth hg hl]
  refine ⟨fun h => (V.domainConclusion_of_finiteOptima B.smooth hg (V.domainGeometry B.smooth hg hl) h).2,?_⟩
  rintro ⟨hf,hn⟩
  apply (V.finiteOptima_iff_loss_two (B := B) hd).mpr
  have hs := B.M.finite_proper_curve hd hf.2.2 (subset_univ _) (fun he => hn (univ_subset_iff.mp he))
  apply hs.subset
  intro x hx
  have ht : ZilberPink.point x ∈ V.chosenCombined hg (V.hodgeSingular hg) := by
    rw [Variation.chosenCombined,V.chosenImageNumerical_eq]
    exact Or.inl ((V.imageNumerical_curve_iff_smooth B.smooth hd z).mpr ⟨x,rfl,hx⟩)
  exact mem_iUnion₂.mpr ⟨ZilberPink.point x,ht,rfl⟩

end ZilberPink.Coordinates.BKU

/-! A fixed fiber can cause a loss of two at a transcendental point. -/

namespace ZilberPink.Legendre.Reciprocal
open Coordinates AffineLine Descent Fuchsian.SpinSquare.Dimension
open private SmallMaps SmallMaps.add SmallMaps.ternary small_single rank_two from ZilberPink.FilteredLie.Gluing
noncomputable section

/-- Freeze the reciprocal Legendre system at any nonalgebraic parameter.
The resulting rank-eight system still has finitely many relative optima. -/
theorem frozen_ternary_loss (u : Line) (hu : ¬ base.M.AlgebraicPoint u) :
    let W := system.frozenPair u
    ∃ E : W.MonodromySplit base.smooth u, TernaryIdeals (A := base) E ∧ W.FiniteOptima ∧
      W.data.a (whole Line) - W.pointOrbitRank u = 2 := by
  intro W
  obtain ⟨E⟩ := W.exists_monodromySplit_smooth base.smooth u
  have ht (V : Variation base.M 2) : SmallMaps (S := base) V u :=
    small_single (rank_two (S := base) le_rfl)
  let f := base.M.regular_const base.M u
  have hc : SmallMaps (S := base) (system.pullback f) u :=
    SmallMaps.add (S := base) (V := left.variation.pullback f) (W := right.variation.pullback f) rfl (ht _) (ht _)
  have hv : SmallMaps (S := base) system u :=
    SmallMaps.add (S := base) (V := left.variation) (W := right.variation) rfl (ht _) (ht _)
  have hs : SmallMaps (S := base) W u :=
    SmallMaps.add (S := base) (V := system.pullback f) (W := system) rfl hc hv
  have hn : ¬ IsAlgebraic ℚ (coord u) := fun h =>
    hu ((stable.singleton_iff_algebraicPoint u).mp ((singleton_defined_iff stable u).mpr h))
  refine ⟨E,SmallMaps.ternary hs E,finiteOptima_frozen_system u hn,?_⟩
  obtain ⟨D⟩ := system.exists_monodromySplit_smooth base.smooth u
  have ha := (ranks u).2.2
  have hm := (D.orbitFromMonodromy_iff (B := base)).mpr ((moving_ranks D).2.2.1.trans ha.symm)
  have hg : W.data.a (whole Line) = system.pointOrbitRank u + system.data.a (whole Line) :=
    system.frozen_sum_rank (A := base) (B := base) system rfl hm u
  rw [hg,ha,show W.pointOrbitRank u = system.pointOrbitRank u from system.frozenPair_point u]
  omega

theorem exists_ternary_nonalgebraic_loss :
    ∃ (u : Line) (E : (system.frozenPair u).MonodromySplit base.smooth u),
      TernaryIdeals (A := base) E ∧ (system.frozenPair u).FiniteOptima ∧
        (system.frozenPair u).highOrbitLoss (B := base) u ∧ ¬ base.M.AlgebraicPoint u := by
  obtain ⟨z,hz⟩ : ∃ z : ℂ, ¬ IsAlgebraic ℚ z := by
    by_contra! h
    have hc : (Set.univ : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun t _ => h t
    exact Set.not_countable_univ (α := ℝ) (hc.preimage Complex.ofReal_injective)
  let u : Line := of z (fun h => hz (algebraic_poles z h))
  have hn : ¬ base.M.AlgebraicPoint u := fun h =>
    hz ((singleton_defined_iff stable u).mp ((stable.singleton_iff_algebraicPoint u).mpr h))
  obtain ⟨E,ht,hf,he⟩ := frozen_ternary_loss u hn
  refine ⟨u,E,ht,hf,?_,hn⟩
  change (system.frozenPair u).data.a (ZilberPink.point u) + 2 ≤ (system.frozenPair u).data.a (whole Line)
  rw [Variation.domain_point]
  omega

end
end ZilberPink.Legendre.Reciprocal
