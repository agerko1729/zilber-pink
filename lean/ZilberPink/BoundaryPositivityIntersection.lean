import ZilberPink.MovingTestSemicontinuity
import ZilberPink.ACVConverge

/-! Lifting vectors in an intersection of a varying flag step with a fixed
weight level when the intersection dimension is constant. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Module Filter WeightEstimate SplitAnalytic
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {N L : Mat r} {α : Type*} {l : Filter α} {B : α → Mat r}

theorem lift_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (A : Vec r →ₗ[ℂ] E) (C : α → Vec r →ₗ[ℂ] E) (h : ∀ v, Tendsto (fun x => C x v) l (𝓝 (A v)))
    (hd : ∀ᶠ x in l, finrank ℂ A.ker ≤ finrank ℂ (C x).ker) {v : Vec r} (hv : v ∈ A.ker) :
    ∃ U : α → Vec r, Tendsto U l (𝓝 v) ∧ ∀ᶠ x in l, U x ∈ (C x).ker := by
  obtain ⟨g,hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨G,hG⟩ := g.exists_extend
  have he (u : Vec r) : A (G (A u)) = A u := by
    have hu : G (A u) = g (A.rangeRestrict u) := LinearMap.congr_fun hG (A.rangeRestrict u)
    rw [hu]
    exact congrArg Subtype.val (LinearMap.congr_fun hg (A.rangeRestrict u))
  let T := fun x => LinearMap.toMatrix' (LinearMap.id + G.comp (C x - A))
  have ht (x) (u : Vec r) : (T x).mulVec u = u + G (C x u - A u) := by
    rw [show T x = _ from rfl,LinearMap.toMatrix'_mulVec];rfl
  have ht' (u : Vec r) : Tendsto (fun x => (T x).mulVec u) l (𝓝 u) := by
    simp_rw [ht]
    simpa only [Function.comp_def,sub_self,map_zero,add_zero] using
      (((G.continuous_of_finiteDimensional.tendsto _).comp ((h u).sub_const (A u))).const_add u)
  have hT : Tendsto T l (𝓝 1) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have h₁ := tendsto_pi_nhds.mp (ht' (Pi.single j 1)) i
    simp only [mulVec_single_one,col_apply] at h₁
    simpa only [Matrix.one_apply,Pi.single_apply] using h₁
  have hc : ContinuousAt Inv.inv (1:Mat r) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (by simp)
  refine ⟨fun x => (T x)⁻¹.mulVec v,?_,?_⟩
  · simpa only [inv_one,one_mulVec,Function.comp_def] using
      tendsto_action (hc.tendsto.comp hT) (tendsto_const_nhds (x := v))
  filter_upwards [hd,hT.eventually (continuous_id.matrix_det.continuousAt.eventually_ne
    (show (1:Mat r).det ≠ 0 by simp))] with x hd hn
  have hu := isUnit_iff_ne_zero.mpr hn
  have hi : Function.Injective (T x).mulVecLin := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr hu)
  let f := LinearEquiv.ofBijective (T x).mulVecLin ⟨hi,LinearMap.surjective_of_injective hi⟩
  have hs : (C x).ker.map f.toLinearMap = A.ker := by
    refine Submodule.eq_of_le_of_finrank_le ?_ (hd.trans (f.finrank_map_eq _).ge)
    rintro _ ⟨u,hh,rfl⟩
    change A ((T x).mulVec u) = 0
    change C x u = 0 at hh
    rw [ht,hh,zero_sub,map_neg,map_add,map_neg,he,add_neg_cancel]
  obtain ⟨u,hk,hu'⟩ := hs.ge hv
  change (T x).mulVec u = v at hu'
  rw [←hu',mulVec_mulVec,(T x).nonsing_inv_mul hu,one_mulVec]
  exact hk

theorem lift_intersection (D : Chains N) (p k : ℤ) (hL : L.det ≠ 0) (hb : Tendsto B l (𝓝 L))
    (hd : ∀ᶠ x in l, D.stepDim a L p k ≤ D.stepDim a (B x) p k) {v : Vec r}
    (hv : v ∈ step a L p) (hk : D.Below k v) :
    ∃ U : α → Vec r, Tendsto U l (𝓝 v) ∧ ∀ᶠ x in l, U x ∈ step a (B x) p ∧ D.Below k (U x) := by
  let A := fun T => ((projectStep a p T).toLinearMap-LinearMap.id).prod (D.cutoff k).mulVecLin
  have he (T : Mat r) (ht : T.det ≠ 0) : (A T).ker = stepSpace a T p ⊓ D.level k := by
    ext u
    change ((projector a T p).mulVec u - u, (D.cutoff k).mulVec u) = (0,0) ↔
      u ∈ step a T p ∧ (D.cutoff k).mulVec u = 0
    rw [Prod.mk.injEq,sub_eq_zero]
    exact and_congr_left fun _ => ⟨fun h => h ▸ FixedPart.projection_mem a T p u,
      projector_fixes a T ht p⟩
  have hh (u : Vec r) : Tendsto (fun x => A (B x) u) l (𝓝 (A L u)) := by
    have hc := (analytic_projectStep a p hL).continuousAt.clm_apply (continuousAt_const (y := u))
    exact ((hc.tendsto.comp hb).sub_const u).prodMk_nhds tendsto_const_nhds
  have hn := hb.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hL)
  have hm : ∀ᶠ x in l, finrank ℂ (A L).ker ≤ finrank ℂ (A (B x)).ker := by
    filter_upwards [hn,hd] with x hx hd
    rw [he _ hL,he (B x) hx]
    exact Int.ofNat_le.mp hd
  obtain ⟨U,hU,hu⟩ := lift_kernel (A L) (fun x => A (B x)) hh hm (v := v)
    (by rw [he _ hL];exact ⟨hv,(D.mem_level ..).mpr hk⟩)
  refine ⟨U,hU,?_⟩
  filter_upwards [hn,hu] with x hx hu
  rw [he (B x) hx] at hu
  exact ⟨hu.1,(D.mem_level ..).mp hu.2⟩

end
end ZilberPink.Coordinates.BoundaryPositivity
