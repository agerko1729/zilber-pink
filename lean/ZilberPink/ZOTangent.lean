import ZilberPink.ZOFactor

/-!
# Tangent space to the arithmetic relations of an ordinary tuple

It is the joint kernel of the differentials of the algebraic
polynomials vanishing on the tuple. Any arithmetic chart gives
the same tangent space. The exact low germ for a constant
tuple provides enough independent equations.
-/

namespace ZilberPink.Specialization

open Coordinates Precision Separation Filter MvPolynomial
open scoped Topology
noncomputable section

variable {m d : ℕ} (p : Vec m)

def relationTangent : Submodule ℂ (Vec m) :=
  ⨅ (q : JetRing m) (_ : ∀ e, IsAlgebraic ℚ (q.coeff e)) (_ : eval p q = 0),
    (fderiv ℂ (fun y => eval y q) p).ker

theorem mem_relationTangent (v : Vec m) :
    v ∈ relationTangent p ↔ ∀ q : JetRing m, (∀ e, IsAlgebraic ℚ (q.coeff e)) → eval p q = 0 →
      fderiv ℂ (fun y => eval y q) p v = 0 := by
  simp only [relationTangent,Submodule.mem_iInf,LinearMap.mem_ker]
  rfl

private theorem arithmetic_implicit :
    ∃ (s : Finset (Fin m)) (q : PolyField m) (B : Locus.Chart s q p),
      (∀ i ∈ s, (∀ e, IsAlgebraic ℚ ((q i).coeff e)) ∧ eval p (q i) = 0) ∧
      ∀ᶠ t in 𝓝 0, Specializes p (B.c t) := by
  obtain ⟨L,hl⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hu : Tendsto id (L : Filter ℕ) atTop := tendsto_id.mono_left hl
  obtain ⟨N⟩ := Locus.exists_maximalSystem hu (fun _ => p)
  let I := RingHom.ker (value p)
  obtain ⟨E,hE⟩ := IsNoetherian.noetherian I
  have hz (q) (hq : q ∈ E) : ∀ᶠ a in (L : Filter ℕ), ∀ᶠ t in 𝓝 0, value ((N.chart a).c t) q = 0 := by
    have hv : value p q = 0 := (show q ∈ I from hE ▸ Submodule.subset_span hq)
    have hh := N.exactLocus hu _ (lowHeight_const hu (Chow.algebraic_map q))
      (.of_forall (fun _ => (eval_map _ _ _).trans hv))
    simpa only [value,coe_eval₂Hom,eval_map] using hh
  have ha (i) : ∀ᶠ a in (L : Filter ℕ), ∀ e, IsAlgebraic ℚ ((N.p a i).coeff e) :=
    (N.system.low i).eventually_tests.mono fun _ h => (exists_test_iff _).mp ⟨_,h⟩
  obtain ⟨a,hq,h₀,ht⟩ := ((eventually_all.mpr ha).and (N.system.zero.and ((eventually_all_finset E).mpr hz))).exists
  refine ⟨N.s,N.p a,N.chart a,fun i hi => ⟨hq i,h₀ i hi⟩,?_⟩
  filter_upwards [(eventually_all_finset E).mpr ht] with t he
  have hr : I ≤ RingHom.ker (value ((N.chart a).c t)) := by
    rw [← hE,Submodule.span_le]
    exact he
  exact hr

/-- At most one relation per coordinate suffices for the tangent test.
This concerns the differentials at this point, not global generation of
the ideal of all relations. -/
theorem finite_tangent_equations :
    ∃ q : Fin m → JetRing m,
      (∀ i, (∀ e, IsAlgebraic ℚ ((q i).coeff e)) ∧ eval p (q i) = 0) ∧
      ∀ v, v ∈ relationTangent p ↔ ∀ i, fderiv ℂ (fun z => eval z (q i)) p v = 0 := by
  obtain ⟨s,q,B,hq,hB⟩ := arithmetic_implicit p
  let a := fun i => if i ∈ s then q i else 0
  have ha (i) : (∀ e, IsAlgebraic ℚ ((a i).coeff e)) ∧ eval p (a i) = 0 := by
    unfold a
    split
    · rename_i hi;exact hq i hi
    exact ⟨fun _ => isAlgebraic_zero,map_zero _⟩
  refine ⟨a,ha,fun v => ⟨fun h i => (mem_relationTangent _ _).mp h _ (ha i).1 (ha i).2,fun h => ?_⟩⟩
  have hJ : (Locus.atPoint q p).mulVec v ∈ Locus.free s := by
    intro i hi
    have he := h i
    rw [show a i = q i from if_pos hi] at he
    exact (Locus.differential _ _ _).symm.trans he
  obtain ⟨w,hw⟩ := (B.tangent v).mpr hJ
  rw [←hw]
  apply (mem_relationTangent _ _).mpr
  intro u hu hz
  let f := fun z : Vec m => eval z u
  have hf : AnalyticAt ℂ f (B.c 0) := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) u
  have he : f ∘ B.c =ᶠ[𝓝 0] fun _ => 0 := by
    obtain ⟨u',rfl⟩ := Chow.exists_algebraic_lift hu
    rw [eval_map] at hz
    exact hB.mono fun _ h => (eval_map _ _ _).trans (h u' hz)
  have ht := he.fderiv_eq (𝕜:=ℂ)
  rw [fderiv_comp _ hf.differentiableAt B.analytic.differentiableAt,B.center,fderiv_const_apply] at ht
  exact DFunLike.congr_fun ht w

variable {p}

theorem Chart.tangent_range (C : Chart p d) :
    (fderiv ℂ C.g 0).toLinearMap.range = relationTangent p := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    apply (mem_relationTangent _ _).mpr
    intro q hq h₀
    let f := fun z : Vec m => eval z q
    have hf : AnalyticAt ℂ f (C.g 0) := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) q
    have he : f ∘ C.g =ᶠ[𝓝 0] fun _ => 0 := by
      obtain ⟨q',rfl⟩ := Chow.exists_algebraic_lift hq
      rw [eval_map] at h₀
      exact C.lands.mono fun _ h => (eval_map _ _ _).trans (h q' h₀)
    have h := he.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp _ hf.differentiableAt C.analytic.differentiableAt,C.center,fderiv_const_apply] at h
    exact DFunLike.congr_fun h v
  intro v hv
  obtain ⟨s,q,B,hq,hB⟩ := arithmetic_implicit p
  have hJ : (Locus.atPoint q p).mulVec v ∈ Locus.free s := by
    intro i hi
    exact (Locus.differential _ _ _).symm.trans ((mem_relationTangent _ _).mp hv _ (hq i hi).1 (hq i hi).2)
  obtain ⟨w,hw⟩ := (B.tangent v).mpr hJ
  let T := C.parameter ∘ B.c
  have ht : T 0 = 0 := by simp [T,Chart.parameter,B.center]
  have hb : Tendsto B.c (𝓝 0) (𝓝 p) := by simpa only [B.center] using B.analytic.continuousAt.tendsto
  have he : C.g ∘ T =ᶠ[𝓝 0] B.c := by
    filter_upwards [hb.eventually C.recover,hB] with t h hp
    exact h hp
  have ha : AnalyticAt ℂ T 0 := (C.analytic_parameter _).comp B.analytic
  have hh := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (ht.symm ▸ C.analytic.differentiableAt) ha.differentiableAt,ht] at hh
  exact ⟨fderiv ℂ T 0 w,(DFunLike.congr_fun hh w).trans hw⟩

end
end ZilberPink.Specialization
