import ZilberPink.JointDominance
import ZilberPink.PeriodFactorOptima

/-!
# Period comparisons over products of curves

Every regular map to a product of smooth irreducible curves
has Hodge lifts for the moving representations with finite
original monodromy on the kernel. The factors and the
source may be arbitrary complex models.
-/

namespace ZilberPink.Coordinates

open Function Set ProjectiveModel
noncomputable section

variable {A B C : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

namespace ProjectiveModel.RegularInCharts

theorem loops_const (y : B.X) (z : A.X) (g : A.M.Loops z) :
    (A.M.regular_const B.M y).loops z g = 1 := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  rfl

theorem hasHodgeLifts_of_constant {b : B.X} (hb : ∀ x, f x = b) : hf.HasHodgeLifts := by
  replace hb : f = fun _ => b := funext hb
  subst f
  intro r V z D h
  let U := D.moving.variation
  let W := WeightedVariation.pullback (B.M.regular_const A.M z) D.moving.weighted
  have hi : ∀ g, U.piMatrices (A.M.point z) g = 1 :=
    fun g => (D.finite_on_normal_iff _).mp h g (loops_const b z g)
  have hi' : Injective (1 : Mat D.s).mulVec := by intro u v he; simpa only [Matrix.one_mulVec] using he
  refine ⟨W,(1 : Mat D.s),hi',?_⟩
  intro g
  change (U.pullback (A.M.regular_const A.M z)).piMatrices (A.M.point z) g * 1 = 1 * U.piMatrices (A.M.point z) g
  rw [U.piMatrices_pullback]
  change U.piMatrices (A.M.point z) ((A.M.regular_const A.M z).loops z g) * 1 = 1 * U.piMatrices (A.M.point z) g
  rw [hi,hi]

theorem hasHodgeLifts_of_curve (hd : sdim (whole B.X) ≤ 1) : hf.HasHodgeLifts := by
  intro r V z D hD
  letI := B.M.t1
  by_cases he : hf.imageClosure (whole A.X) = whole B.X
  · refine hf.hasHodgeLifts_of_denseRange ?_ D hD
    have h := congrArg (fun Z : Subvariety B.X => (Z : Set B.X)) he
    change closure (f '' univ) = univ at h
    rw [image_univ] at h
    exact dense_iff_closure_eq.mpr h
  obtain ⟨b,hb⟩ := eq_point_of_lt_curve B.smooth.1 hd he
  refine hf.hasHodgeLifts_of_constant (b := b) ?_ D hD
  intro x
  have hx : f x ∈ (hf.imageClosure (whole A.X) : Set B.X) := subset_closure ⟨x,mem_univ _,rfl⟩
  rw [hb] at hx
  exact hx

end ProjectiveModel.RegularInCharts

namespace ModelObj

def HasHodgeLifts (B : ModelObj) : Prop :=
  ∀ {A : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f), hf.HasHodgeLifts

theorem hasHodgeLifts_of_curve (B : ModelObj) (hd : sdim (whole B.X) ≤ 1) : B.HasHodgeLifts :=
  fun hf => hf.hasHodgeLifts_of_curve hd

theorem HasHodgeLifts.product (hb : B.HasHodgeLifts) (hc : C.HasHodgeLifts) : (B.product C).HasHodgeLifts := by
  intro S g hg
  have hu : ((B.M.regular_fst C.M).comp hg).HasHodgeLifts := hb _
  have hv : ((B.M.regular_snd C.M).comp hg).HasHodgeLifts := hc _
  intro r V z E h
  exact hu.segreMk hv E h

theorem HasHodgeLifts.power (hb : B.HasHodgeLifts) (hc : C.HasHodgeLifts) (k : ℕ) :
    (B.power C k).HasHodgeLifts := by
  induction k with
  | zero => exact hb
  | succ k ih => exact ih.product hc

end ModelObj

theorem Variation.finiteOptima_one_of_hodgeLifts {r : ℕ} (V : Variation B.M r) (hp : V.data.p (whole B.X) = 1)
    (hn : (V.pullback hf).data.p (whole A.X) ≠ 0) {g : A.X → C.X} (hg : A.M.RegularInCharts C.M g)
    (h : hg.HasHodgeLifts) (hc : C.M.StableOverAlgebraics) {z : A.X} (hz : (V.pullback hf).FiniteKernelImage hg z)
    (ha : ∀ W : WeightedVariation C.M 0, C.ArithmeticJointFinite W) : V.FiniteOptima :=
  (V.finiteOptima_iff_nonconstant_one B.smooth hp hf hn A.smooth).mpr (h.finiteOptima hc hz ha)

end
end ZilberPink.Coordinates
