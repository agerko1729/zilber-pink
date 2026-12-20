import ZilberPink.ReturnTraceAction
import ZilberPink.PhysicalIndexSimilarity
import ZilberPink.BoundaryFamilyPull

/-!
# Changing the path and gauge in a return problem
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Coordinates

variable {r : ℕ} {A B C : Mat r}

theorem Similar.refl (A : Mat r) : Similar A A := ⟨1,by simp,by simp⟩

theorem Similar.symm (h : Similar A B) : Similar B A := by
  obtain ⟨T,hd,he⟩ := h
  have hu := isUnit_iff_ne_zero.mpr hd
  refine ⟨T⁻¹,(isUnit_nonsing_inv_det _ hu).ne_zero,?_⟩
  calc
    A*T⁻¹ = T⁻¹*(T*A)*T⁻¹ := by rw [nonsing_inv_mul_cancel_left _ _ hu]
    _ = T⁻¹*B := by rw [←he,mul_assoc,mul_nonsing_inv_cancel_right _ _ hu]

theorem Similar.trans (h : Similar A B) (k : Similar B C) : Similar A C := by
  obtain ⟨T,ht,he⟩ := h
  obtain ⟨U,hu,hf⟩ := k
  exact ⟨U*T,by rw [det_mul];exact mul_ne_zero hu ht,by rw [←mul_assoc,hf,mul_assoc,he,mul_assoc]⟩

end ZilberPink.Fuchsian.Physical

namespace ZilberPink.Fuchsian.MeridianLimit

open Matrix Physical Coordinates Infinitesimal Filter Set BoundaryFamily DiskFlow
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {r : ℕ} {D D' : Set ℂ} {x y : D} {x' : D'} {A B K : ℂ → Mat r}

structure Invariant (f : Mat r → ℂ) : Prop where
  continuous : Continuous f
  same : ∀ {L M}, Similar L M → f L = f M

theorem det_invariant : Invariant (fun A : Mat r => A.det) := by
  refine ⟨continuous_id.matrix_det,?_⟩
  rintro A B ⟨T,ht,he⟩
  have h := congrArg Matrix.det he
  rw [det_mul,det_mul,mul_comm B.det] at h
  exact mul_left_cancel₀ ht h.symm

theorem trace_invariant : Invariant (fun A : Mat r => A.trace) := by
  refine ⟨(traceLinearMap (Fin r) ℂ ℂ).toContinuousLinearMap.continuous,?_⟩
  rintro A B ⟨T,ht,he⟩
  have hu := isUnit_iff_ne_zero.mpr ht
  calc
    A.trace = (T⁻¹ * (T*A)).trace := by rw [nonsing_inv_mul_cancel_left _ _ hu]
    _ = ((B*T)*T⁻¹).trace := by rw [he,trace_mul_comm]
    _ = B.trace := by rw [mul_assoc,mul_nonsing_inv _ hu,mul_one]

variable {f : Mat r → ℂ} (h : Invariant f)

include h in
theorem Invariant.power (n : ℕ) : Invariant (fun A => f (A^n)) := by
  refine ⟨h.continuous.comp (continuous_id.pow _),?_⟩
  rintro A B ⟨T,ht,he⟩
  exact h.same ⟨T,ht,((show SemiconjBy T A B from he.symm).pow_right n).eq.symm⟩

theorem similar_initial {L : Mat r} (hd : L.det ≠ 0) (γ : Path x x) (ha : ∀ t, AnalyticAt ℂ A (γ t).val) :
    Similar (returnMatrix A γ L) (returnMatrix A γ 1) := by
  have ht := returnMatrix_mul ha 1 L hd
  rw [one_mul] at ht
  exact ⟨L,hd,by rw [ht,mul_assoc,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)]⟩

theorem similar_around (ha : AnalyticOnNhd ℂ A D) {L : Mat r} (hd : L.det ≠ 0)
    (η : Path x y) (γ : Path y y) :
    Similar (returnMatrix A ((η.trans γ).trans η.symm) L) (returnMatrix A γ 1) := by
  let T := (linearTable ha).transport
  have he : T.move (η.symm.trans η) = 1 := by
    rw [T.homotopic (Path.Homotopic.symm_trans η)]
    exact map_one ((linearTable ha).loops y)
  let U := T.move η L
  have hu : U.det ≠ 0 := (reach_move ha η L).det ha hd
  have hb : T.move η (T.move ((η.trans γ).trans η.symm) L) = T.move γ U := by
    rw [T.compose,T.compose,Equiv.trans_apply,Equiv.trans_apply,← Equiv.trans_apply,← T.compose,he]
    rfl
  refine ⟨U,hu,?_⟩
  rw [returnMatrix_eq_transport ha,returnMatrix_eq_transport ha,inv_one,one_mul,← move_mul,one_mul]
  unfold U T
  rw [← move_mul,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)]
  exact hb.symm

theorem similar_change (γ : Path x x) (δ : Path x' x') {g : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ A D') (hb : ∀ t, AnalyticAt ℂ B (γ t).val)
    (hg : ∀ t, AnalyticAt ℂ g (γ t).val) (he : ∀ t, g (γ t).val = (δ t).val)
    (hk : ∀ t, ∀ᶠ z in 𝓝 (γ t).val, Between (pull g A) B K z) (hd : (K x.val).det ≠ 0) :
    Similar (returnMatrix B γ 1) (returnMatrix A δ 1) := by
  obtain ⟨u,hu,h₀,_⟩ := (linearTable ha).transport.continuation δ 1
  let v := fun t : I => K (γ t).val * u t
  have hv : Along (LinearAt B) γ v := by
    intro t
    obtain ⟨J,hJ,hh⟩ := hu t
    rw [← he t] at hJ
    refine ⟨fun z => K z * J (g z),?_,hh.mono fun s hs => by simp only [v,hs,he]⟩
    filter_upwards [(hg t).eventually_analyticAt,(hg t).continuousAt.eventually hJ,hk t] with z hz ha hK
    have hl : LinearAt (pull g A) (J ∘ g) z :=
      (ha.scomp z hz.differentiableAt.hasDerivAt).congr_deriv (smul_mul_assoc _ _ _).symm
    exact (hK.fun_mul hl).congr_deriv (by simp [sub_mul,mul_assoc])
  have h := (similar_initial hd γ hb).symm
  rw [returnMatrix_eq hb hv (show v 0 = K x.val by simp [v,h₀]),
    show v 1 = K x.val * u 1 by simp [v], nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)] at h
  simpa only [returnMatrix_eq (fun t => ha _ (δ t).property) hu h₀,inv_one,one_mul] using h

include h in
theorem Invariant.initial {L : Mat r} (hd : L.det ≠ 0) (γ : Path x x) (ha : ∀ t, AnalyticAt ℂ A (γ t).val) :
    f (returnMatrix A γ L) = f (returnMatrix A γ 1) :=
  h.same (similar_initial hd γ ha)

include h in
theorem Invariant.around (ha : AnalyticOnNhd ℂ A D) {L : Mat r} (hd : L.det ≠ 0)
    (η : Path x y) (γ : Path y y) :
    f (returnMatrix A ((η.trans γ).trans η.symm) L) = f (returnMatrix A γ 1) :=
  h.same (similar_around ha hd η γ)

include h in
theorem Invariant.change (γ : Path x x) (δ : Path x' x') {g : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ A D') (hb : ∀ t, AnalyticAt ℂ B (γ t).val)
    (hg : ∀ t, AnalyticAt ℂ g (γ t).val) (he : ∀ t, g (γ t).val = (δ t).val)
    (hk : ∀ t, ∀ᶠ z in 𝓝 (γ t).val, Between (pull g A) B K z) (hd : (K x.val).det ≠ 0) :
    f (returnMatrix B γ 1) = f (returnMatrix A δ 1) :=
  h.same (similar_change γ δ ha hb hg he hk hd)

end
end ZilberPink.Fuchsian.MeridianLimit
