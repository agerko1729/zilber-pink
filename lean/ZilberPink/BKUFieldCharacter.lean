import ZilberPink.BKUFieldCharacterTangent
import ZilberPink.BKUFieldRigidity

/-!
# Arithmetic and differential criteria for first-order reality

For a real flat column, first-order reality is equivalent to the
algebraicity of the central column over the field of the base tuple
and tangency of every horizontal speed to the arithmetic relations.
When the base tuple is algebraic, the criterion reduces to absolute
algebraicity of the central column.
-/

namespace ZilberPink.Coordinates.FieldTransport

open Filter Matrix Specialization Set
open scoped Topology
noncomputable section

variable {n d m r : ℕ} {w : Vec n} {A S : Vec d → Mat r} {u : Vec r} {C : Chart w d}
    {p : Vec m → Vec d}

theorem zero_speed_of_horizontal (F : Chart (origin w A u) m)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hi : (A 0).det ≠ 0)
    (hp : AnalyticAt ℂ p 0) (h₀ : p 0 = 0)
    (he : C.g ∘ p =ᶠ[𝓝 0] fun t => F.g t ∘ Fin.castAdd r)
    (hb : ∀ j, IsAlgebraic (IntermediateField.adjoin (algebraicClosure ℚ ℂ) (range w)) ((A 0).mulVec u j))
    (hh : ∀ v, fderiv ℂ (tuple C A u) 0 v ∈ relationTangent (origin w A u)) :
    fderiv ℂ (flat F p) 0 = 0 := by
  let T := tuple C A u ∘ p
  have hT : AnalyticAt ℂ T 0 :=
    (Segre.analyticAt_append C.analytic (CovariantRow.analytic_column ha u)).comp_of_eq hp h₀
  let a := fun t => (p t,T t)
  let b := fun t => (p t,F.g t)
  have hd : fderiv ℂ a 0 = fderiv ℂ b 0 := by
    have h₁ := (hp.differentiableAt.hasFDerivAt.prodMk hT.differentiableAt.hasFDerivAt).fderiv
    have h₂ := (hp.differentiableAt.hasFDerivAt.prodMk F.analytic.differentiableAt.hasFDerivAt).fderiv
    change fderiv ℂ a 0 = _ at h₁
    change fderiv ℂ b 0 = _ at h₂
    rw [h₁,h₂,show fderiv ℂ T 0 = _ from differential_of_horizontal F ha hp h₀ he hb hh]
  have h₁ : a 0 = (0,origin w A u) := by simp only [a,T,Function.comp_apply,tuple,h₀,C.center,origin]
  have h₂ : b 0 = (0,origin w A u) := by simp only [b,h₀,F.center]
  have hback : AnalyticAt ℂ (back A) (0,origin w A u) := by
    refine analyticAt_pi_iff.mpr fun i => ?_
    change AnalyticAt ℂ (fun t : Vec d × Vec (n+r) => ∑ j, (A t.1)⁻¹ i j * t.2 (Fin.natAdd n j))
      (0,origin w A u)
    refine Finset.analyticAt_fun_sum Finset.univ fun j _ => ?_
    exact ((analytic_inverse_frame ha hi i j).comp_of_eq analyticAt_fst rfl).fun_mul
      (analyticAt_pi_iff.mp analyticAt_snd (Fin.natAdd n j))
  have hflat : back A ∘ a =ᶠ[𝓝 0] fun _ => u := by
    have ht : Tendsto p (𝓝 0) (𝓝 0) := by simpa only [h₀] using hp.continuousAt.tendsto
    filter_upwards [ht.eventually ((analytic_det_frame ha).continuousAt.eventually_ne hi)] with t ht
    have he : T t ∘ Fin.natAdd n = (A (p t)).mulVec u := funext fun j => Fin.append_right _ _ j
    change (A (p t))⁻¹.mulVec (T t ∘ Fin.natAdd n) = _
    rw [he,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht),one_mulVec]
  have heq : fderiv ℂ (back A ∘ a) 0 = fderiv ℂ (back A ∘ b) 0 := by
    have ha : DifferentiableAt ℂ a 0 := (hp.prod hT).differentiableAt
    have hb : DifferentiableAt ℂ b 0 := (hp.prod F.analytic).differentiableAt
    rw [fderiv_comp _ (h₁.symm ▸ hback.differentiableAt) ha,
      fderiv_comp _ (h₂.symm ▸ hback.differentiableAt) hb,h₁,h₂,hd]
  change fderiv ℂ (back A ∘ b) 0 = 0
  rw [←heq,hflat.fderiv_eq,fderiv_const_apply]

theorem parallel_of_horizontal (D : BaseDeRham C.g A S)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hi : (A 0).det ≠ 0)
    (hb : ∀ j, IsAlgebraic (IntermediateField.adjoin (algebraicClosure ℚ ℂ) (range w)) ((A 0).mulVec u j))
    (hh : ∀ v, fderiv ℂ (tuple C A u) 0 v ∈ relationTangent (origin w A u)) :
    Parallel C A u := by
  obtain ⟨_,F,hF⟩ := exists_regular_chart (origin w A u)
  obtain ⟨p,hp,h₀,he,_⟩ := F.exists_append_projection C
  exact parallel_of_chart F hp h₀ he
    (flat_eq_const F hF D ha hi hp h₀ he (zero_speed_of_horizontal F ha hi hp h₀ he hb hh))

theorem firstOrderReal_iff_algebraic_horizontal (D : BaseDeRham C.g A S)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hi : (A 0).det ≠ 0) (hu : star u = u) :
    FirstOrderReal C A u ↔
      (∀ j, IsAlgebraic (IntermediateField.adjoin (algebraicClosure ℚ ℂ) (range w)) ((A 0).mulVec u j)) ∧
      ∀ v, fderiv ℂ (tuple C A u) 0 v ∈ relationTangent (origin w A u) :=
  ⟨fun h => ⟨h.algebraic_over_tuple ha hi hu,h.horizontal ha hi hu⟩,
    fun h => (parallel_of_horizontal D ha hi h.1 h.2).firstOrderReal hu⟩

/-- If the entire central tuple is algebraic, each conjugate fixes
it. In this case no connection is needed. -/
theorem parallel_of_algebraic (hi : (A 0).det ≠ 0) (hw : ∀ i, IsAlgebraic ℚ (w i))
    (hb : ∀ j, IsAlgebraic ℚ ((A 0).mulVec u j)) : Parallel C A u := by
  let o := origin w A u
  have ho (j : Fin (n+r)) : IsAlgebraic ℚ (o j) := by
    induction j using Fin.addCases with
    | left j => simpa only [o,origin,Fin.append_left] using hw j
    | right j => simpa only [o,origin,Fin.append_right] using hb j
  have ht : Tendsto Prod.fst (𝓝 ((0 : Vec d),o)) (𝓝 0) := continuous_fst.tendsto _
  filter_upwards [ht.eventually C.coords] with t hc h
  obtain ⟨he,σ,hσ⟩ := h
  have hs : t.2 = o := hσ.trans (funext fun j => σ.fix (ho j))
  have hw' : C.g t.1 = w := by
    rw [he,hs]
    exact funext fun i => Fin.append_left _ _ i
  have h₀ : t.1 = 0 := by
    rw [hw'] at hc
    exact add_left_cancel (hc.symm.trans (add_zero _).symm)
  have hb' : t.2 ∘ Fin.natAdd n = (A 0).mulVec u := by
    rw [hs]
    exact funext fun j => Fin.append_right _ _ j
  rw [back,h₀,hb',mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hi),one_mulVec]

theorem firstOrderReal_iff_algebraic_column
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hi : (A 0).det ≠ 0) (hu : star u = u)
    (hw : ∀ i, IsAlgebraic ℚ (w i)) :
    FirstOrderReal C A u ↔ ∀ j, IsAlgebraic ℚ ((A 0).mulVec u j) :=
  ⟨fun h => h.algebraic_column ha hi hu hw,fun h => (parallel_of_algebraic hi hw h).firstOrderReal hu⟩

end
end ZilberPink.Coordinates.FieldTransport
