import ZilberPink.GroupRigidityArithmetic

/-! Near a simultaneous similarity orbit, a conjugator can be chosen close to the identity. -/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation PlaneFlag Infinitesimal AffineLine PathCover
open RiemannCover.Inertia Physical ConjugateReturn LogDegree MeridianLimit
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {A : ℂ → Mat r} {d : Fin r → ℤ} {N : PolMat r}

open Metric

variable {I : Type} (T : I → Mat r)

def intertwiners (Y : I → Mat r) : Submodule ℂ (Mat r) where
  carrier := {M | ∀ i, Y i * M = M * T i}
  zero_mem' := by simp
  add_mem' h g i := by rw [mul_add,add_mul,h i,g i]
  smul_mem' c _ h i := by rw [mul_smul_comm,smul_mul_assoc,h i]

theorem closed_intertwiners : IsClosed {p : (I → Mat r) × Mat r | p.2 ∈ intertwiners T p.1} := by
  change IsClosed {p : (I → Mat r) × Mat r | ∀ i, p.1 i * p.2 = p.2 * T i}
  rw [setOf_forall]
  exact isClosed_iInter fun i => isClosed_eq (((continuous_apply i).comp continuous_fst).mul continuous_snd)
    (continuous_snd.mul continuous_const)

variable (J : Mat r →ₗ[ℂ] intertwiners T T) (hj : ∀ M : intertwiners T T, J M.val = M)

include hj in
theorem projection_bound : ∀ᶠ Y in 𝓝 T, ∀ M ∈ intertwiners T Y, ‖M‖ ≤ 2 * ‖J M‖ := by
  have h : ∀ᶠ Y in 𝓝 T, ∀ M ∈ sphere (0 : Mat r) 1, M ∈ intertwiners T Y → 1 ≤ 2 * ‖J M‖ := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro M hm
    by_cases he : M ∈ intertwiners T T
    · have ht : 1 < 2 * ‖J M‖ := by
        rw [hj ⟨M,he⟩,show ‖(⟨M,he⟩ : intertwiners T T)‖ = 1 by simpa using hm]
        norm_num
      have hc : Continuous (fun p : (I → Mat r) × Mat r => 2 * ‖J p.2‖) :=
        continuous_const.mul ((J.continuous_of_finiteDimensional.comp continuous_snd).norm)
      have he' : ∀ᶠ p in 𝓝 (T,M), 1 < 2 * ‖J p.2‖ :=
        continuousAt_const.eventually_lt (hc.continuousAt (x:=(T,M))) ht
      exact he'.mono fun _ h _ => h.le
    exact ((closed_intertwiners T).isOpen_compl.eventually_mem (x:=(T,M)) he).mono fun _ h g => (h g).elim
  filter_upwards [h] with Y h M hm
  by_cases hz : M = 0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  let c := (‖M‖:ℂ)⁻¹
  have hc : ‖c‖ = ‖M‖⁻¹ := by simp [c]
  have ht := h (c • M) (by simp [norm_smul,hc,hp.ne']) ((intertwiners T Y).smul_mem c hm)
  rw [map_smul,norm_smul,hc,show 2 * (‖M‖⁻¹ * ‖J M‖) = (2 * ‖J M‖) / ‖M‖ by ring] at ht
  simpa only [one_mul] using (le_div_iff₀ hp).mp ht

include hj in
theorem projection_near {M : intertwiners T T} {U : Set (Mat r)} (hu : U ∈ 𝓝 M.val) :
    ∀ᶠ Y in 𝓝 T, ∀ Z ∈ intertwiners T Y, J Z = M → Z ∈ U := by
  have h : ∀ᶠ Y in 𝓝 T, ∀ Z ∈ closedBall (0:Mat r) (2*‖M‖), Z ∈ intertwiners T Y → J Z = M → Z ∈ U := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro Z _
    by_cases he : Z ∈ intertwiners T T
    · by_cases hm : J Z = M
      · have hz : Z = M.val := congrArg Subtype.val ((hj ⟨Z,he⟩).symm.trans hm)
        subst Z
        exact ((continuous_snd.continuousAt (x:=(T,M.val))).eventually hu).mono fun _ h _ _ => h
      have hc : Continuous (fun p : (I → Mat r) × Mat r => J p.2) :=
        J.continuous_of_finiteDimensional.comp continuous_snd
      exact ((hc.continuousAt (x:=(T,Z))).eventually_ne hm).mono fun _ h _ g => (h g).elim
    exact ((closed_intertwiners T).isOpen_compl.eventually_mem (x:=(T,Z)) he).mono fun _ h g _ => (h g).elim
  filter_upwards [projection_bound T J hj,h] with Y hb h Z hz hm
  exact h Z (mem_closedBall_zero_iff.mpr (hm ▸ hb Z hz)) hz hm

theorem near_intertwiner {U : Set (Mat r)} (hu : U ∈ 𝓝 (1:Mat r)) :
    ∀ᶠ Y in 𝓝 T, (∃ M ∈ intertwiners T Y, M.det ≠ 0) → ∃ M ∈ U, M ∈ intertwiners T Y := by
  let C := intertwiners T T
  obtain ⟨J,hj⟩ := C.subtype.exists_leftInverse_of_injective C.ker_subtype
  have hh (M : C) : J M.val = M := LinearMap.congr_fun hj M
  let w : C := ⟨1,fun _ => by simp⟩
  filter_upwards [projection_bound T J hh,projection_near T J hh (M:=w) hu] with Y hb hn h
  obtain ⟨M,hm,hd⟩ := h
  let f := J.comp ((LinearMap.mulLeft ℂ M).comp C.subtype)
  have ht (Z : C) : M * Z.val ∈ intertwiners T Y := by
    intro i
    rw [←mul_assoc,hm i,mul_assoc,Z.property i,←mul_assoc]
  have hi : Injective f := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun Z hz => by
    have h := hb _ (ht Z)
    change J (M*Z.val) = 0 at hz
    rw [hz,norm_zero,mul_zero] at h
    apply Subtype.ext
    exact ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)).mul_left_cancel
      ((norm_eq_zero.mp (h.antisymm (norm_nonneg _))).trans (mul_zero M).symm))
  obtain ⟨Z,hZ⟩ := LinearMap.surjective_of_injective hi w
  exact ⟨M * Z.val,hn _ (ht Z) hZ,ht Z⟩

end
end ZilberPink.ScottMotion
