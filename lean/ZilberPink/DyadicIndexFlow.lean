import ZilberPink.DyadicLieClosure
import ZilberPink.DyadicLieDensity

/-!
# Infinitesimal invariance in a connected matrix group

An additive one-parameter representation with derivative at
the origin preserving a subspace preserves it everywhere.
The same test on a spanning family of Lie directions then
works in every regular representation.
-/

namespace ZilberPink.Coordinates.PadicLie

open Set Filter NormedSpace MatrixWords
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r s : ℕ}

private theorem flow_deriv {P : ℂ → Mat s} {Y : Mat s}
    (ha : ∀ t u, P (t+u) = P t * P u)
    (hd : ∀ i j, HasDerivAt (fun t => P t i j) (Y i j) 0)
    (t : ℂ) (v : Vec s) : HasDerivAt (fun z => (P z).mulVec v) ((P t).mulVec (Y.mulVec v)) t := by
  have h (i j : Fin s) : HasDerivAt (fun z => P z i j) ((P t * Y) i j) t := by
    have he : (fun z => P z i j) = fun z => ∑ k, P t i k * P (z-t) k j := by
      funext z
      rw [← Matrix.mul_apply,← ha,add_sub_cancel]
    rw [he,Matrix.mul_apply]
    apply HasDerivAt.fun_sum
    intro k _
    have h' : HasDerivAt (fun z => P z k j) (Y k j) (t-t) := by simpa only [sub_self] using hd k j
    simpa only [Function.comp_def,id_eq,mul_one] using
      (h'.comp (h := fun z : ℂ => z - t) t ((hasDerivAt_id t).sub_const t)).const_mul (P t i k)
  rw [Matrix.mulVec_mulVec]
  refine hasDerivAt_pi.mpr fun i => ?_
  change HasDerivAt (fun z => ∑ j, P z i j * v j) (∑ j, (P t * Y) i j * v j) t
  exact HasDerivAt.fun_sum fun j _ => (h i j).mul_const (v j)

private theorem flow_invariant {P : ℂ → Mat s} {Y : Mat s} {U : Submodule ℂ (Vec s)}
    (h₀ : P 0 = 1) (ha : ∀ t u, P (t+u) = P t * P u)
    (hd : ∀ i j, HasDerivAt (fun t => P t i j) (Y i j) 0) (hY : MapsTo Y.mulVec U U)
    (t : ℂ) : MapsTo (P t).mulVec U U := by
  intro v hv
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).mp
  intro e he
  let p := LinearMap.toContinuousLinearMap e
  let g := fun (x : Vec s) (z : ℂ) => p ((P z).mulVec x)
  have hg (x : Vec s) (z : ℂ) : HasDerivAt (g x) (g (Y.mulVec x) z) z :=
    p.hasFDerivAt.comp_hasDerivAt z (flow_deriv ha hd z x)
  have hh (n : ℕ) : ∀ x ∈ U, iteratedDeriv n (g x) 0 = 0 := by
    induction n with
    | zero =>
      intro x hx
      simp only [iteratedDeriv_zero,g,h₀,Matrix.one_mulVec]
      exact (Submodule.mem_dualAnnihilator _).mp he _ hx
    | succ n ih =>
      intro x hx
      rw [iteratedDeriv_succ',show deriv (g x) = g (Y.mulVec x) from funext fun z => (hg x z).deriv]
      exact ih _ (hY hx)
  have hA (z : ℂ) : AnalyticAt ℂ (g v) z :=
    (show Differentiable ℂ (g v) from fun u => (hg v u).differentiableAt).analyticAt z
  have htop : analyticOrderAt (g v) 0 = ⊤ := by
    by_contra hn
    obtain ⟨n,hn⟩ := ENat.exists_nat_gt hn
    exact hn.not_ge ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hA 0)).mpr
      (fun i _ => hh i v hv))
  exact congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 hA).mp htop) t

theorem invariant_of_generators {G : Set (Mat r)} (hG : RationalGroup G) (hc : IsPreconnected G)
    (F : Mat r → Mat s) (hr : ∀ i j, FrameRegular (fun A => F A i j))
    (h₁ : F 1 = 1) (hm : ∀ A ∈ G, ∀ B ∈ G, F (A*B) = F A * F B)
    {I : Type*} (X : I → Mat r) (hs : Submodule.span ℂ (range X) = lieSpace hG)
    (Y : I → Mat s) (hd : ∀ k i j, HasDerivAt (fun t : ℂ => F (exp (t • X k)) i j) (Y k i j) 0)
    {U : Submodule ℂ (Vec s)} (hY : ∀ k, MapsTo (Y k).mulVec U U) :
    ∀ T ∈ G, MapsTo (F T).mulVec U U := by
  let S := {T ∈ G | MapsTo (F T).mulVec U U}
  have ho : 1 ∈ S := ⟨hG.one_mem,by simp [h₁,MapsTo]⟩
  have hp : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S := by
    intro A hA B hB
    refine ⟨hG.mul_mem _ hA.1 _ hB.1,fun v hv => ?_⟩
    rw [hm A hA.1 B hB.1,← Matrix.mulVec_mulVec]
    exact hA.2 (hB.2 hv)
  have ht : lieSpace hG ≤ Arithmetic.matrixTangent S := by
    rw [← hs,Submodule.span_le]
    rintro _ ⟨k,rfl⟩
    have hX : X k ∈ lieSpace hG := hs ▸ Submodule.subset_span (mem_range_self k)
    let f := fun t : ℂ => exp (t • X k)
    have he (t : ℂ) : f t ∈ S := by
      refine ⟨hG.exp_smul_mem hX t,?_⟩
      apply flow_invariant (P := fun z => F (f z)) (by simp [f,h₁]) _ (hd k) (hY k)
      intro z u
      change F (f (z+u)) = F (f z) * F (f u)
      rw [show f (z+u) = f z * f u from ?_,hm _ (hG.exp_smul_mem hX z) _ (hG.exp_smul_mem hX u)]
      unfold f
      rw [add_smul]
      exact Matrix.exp_add_of_commute _ _ (((Commute.refl (X k)).smul_left _).smul_right _)
    apply Arithmetic.tangent_of_mem_lie
    refine ⟨f,by simp [f],Eventually.of_forall (fun t => ⟨hG.det_ne (he t).1,subset_affine _ (he t)⟩),?_⟩
    intro i j
    let p := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
    have ha : AnalyticAt ℂ f 0 := (exp_analytic _).comp (analyticAt_id.fun_smul analyticAt_const)
    have hf : HasDerivAt f (X k) 0 := by
      simpa only [zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const (X k) (0:ℂ)
    exact ⟨(p.analyticAt _).comp ha,(p.hasFDerivAt.comp_hasDerivAt 0 hf).deriv⟩
  have he := hG.subset_frameClosure_of_tangent hc ho hp ht
  intro T hT
  apply mapsTo_of_mem_affine (S := F '' S)
  · rintro _ ⟨B,hB,rfl⟩
    exact hB.2
  intro q hq
  exact (FrameRegular.eval_polynomial (fun ij : Fin s × Fin s => hr ij.1 ij.2) q).zero_of_mem_closure
    (fun _ hx => hG.det_ne hx.1) (fun _ hx => hq _ (mem_image_of_mem _ hx)) (he hT)

end
end ZilberPink.Coordinates.PadicLie
