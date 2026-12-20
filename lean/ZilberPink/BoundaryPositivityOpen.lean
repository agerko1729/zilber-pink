import ZilberPink.BoundaryPositivitySplit
import ZilberPink.BoundaryPositivityGram

/-! Openness of polarization in the space of isotropic flags, including
changes of real coordinates with a convergent pulled-back pairing. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Filter Set
open scoped Topology
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q R : Matrix (Fin r) (Fin r) ℚ} {H C D : Mat r}

theorem mul_steps (A : Mat r) (h : ∀ p, step a C p = step a D p) (p : ℤ) :
    step a (A*C) p = step a (A*D) p := by
  unfold step
  rw [columnSpace_mul,columnSpace_mul]
  exact congrArg (fun s => A.mulVec '' s) (h p)

theorem real_mul (T : Mat r) (hr : T.map (starRingEnd ℂ) = T)
    (h : ∀ p v, v ∈ piece a H p → star v ∈ piece a H (w-p)) (p : ℤ) (v : Vec r)
    (hv : v ∈ piece a (T*H) p) : star v ∈ piece a (T*H) (w-p) := by
  unfold piece at hv ⊢
  rw [columnSpace_mul] at hv ⊢
  obtain ⟨u,hu,rfl⟩ := hv
  exact ⟨star u,h _ _ hu,by rw [←star_apply,hr]⟩

def pull (Q : Matrix (Fin r) (Fin r) ℚ) (T : Mat r) := T.transpose * Q.map (algebraMap ℚ ℂ) * T

theorem gram_mul (T : Mat r) (hr : T.map (starRingEnd ℂ) = T) (F : Mat r) :
    gram (Q.map (algebraMap ℚ ℂ)) (T*F) = gram (pull Q T) F := by
  rw [gram,transpose_mul,Matrix.map_mul,hr,gram,pull]
  simp only [mul_assoc]

theorem transport_eventually {α : Type*} {l : Filter α} {B T F : α → Mat r}
    (h : Polarized w a R H) (hQ : Q.det ≠ 0) (hp : ∀ i j, Q i j = (-1:ℚ)^w * Q j i)
    (hb : Tendsto B l (𝓝 H)) (ht : Tendsto (fun x => pull Q (T x)) l (𝓝 (R.map (algebraMap ℚ ℂ))))
    (he : ∀ᶠ x in l, (F x).det ≠ 0 ∧ (T x).det ≠ 0 ∧ (T x).map (starRingEnd ℂ) = T x ∧
      ∀ p, step a (F x) p = step a (T x*B x) p) :
    ∀ᶠ x in l, Isotropic w a Q (F x) → F x ∈ polarizedFrames w a Q := by
  have hu := isUnit_iff_ne_zero.mpr h.basis
  let A := fun x => B x * H⁻¹
  have ha : Tendsto A l (𝓝 1) := by
    rw [← H.mul_nonsing_inv hu]
    exact ((continuous_id.matrix_mul continuous_const).tendsto H).comp hb
  let U := fun x => splitting w a H (A x)
  have hU : Tendsto U l (𝓝 H) := by
    have hg := (splitting_continuous h).tendsto.comp ha
    rw [splitting_one h] at hg
    exact hg
  have hG := continuous_gram.continuousAt.tendsto.comp (ht.prodMk_nhds hU)
  filter_upwards [he,ha.eventually (splitting_steps h),hG.eventually (eventually_positive h)]
    with x he hs hg hi
  obtain ⟨hf,hd,hr,he⟩ := he
  have hh : A x * H = B x := by simp [A,mul_assoc,H.nonsing_inv_mul hu]
  rw [hh] at hs
  let M := T x * U x
  have hm (p) : step a (F x) p = step a M p := (he p).trans (mul_steps _ hs.2 p)
  have hi' : Isotropic w a Q M := fun p v u hv hu => hi p v u ((hm _).symm.subset hv) ((hm _).symm.subset hu)
  have hr' := real_mul _ hr (splitting_real h (A x))
  refine ⟨hf,M,⟨?_,hQ,hp,hr',hi'.orthogonal hr',hg Q M (gram_mul _ hr _)⟩,hm⟩
  rw [show M = _ from rfl,det_mul]
  exact mul_ne_zero hd hs.1

theorem eventually_polarized (h : C ∈ polarizedFrames w a Q) :
    ∀ᶠ F in 𝓝 C, Isotropic w a Q F → F ∈ polarizedFrames w a Q := by
  obtain ⟨hd,H,hH,he⟩ := h
  let B := fun F : Mat r => F * C⁻¹ * H
  have hb : Tendsto B (𝓝 C) (𝓝 H) := by
    have hc : Continuous B := (continuous_id.matrix_mul continuous_const).matrix_mul continuous_const
    have hh : B C = H := by simp [B,C.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hd)]
    simpa only [hh] using hc.tendsto C
  apply transport_eventually (T:=fun _ => 1) hH hH.nondegenerate hH.parity hb
  · simp [pull]
  filter_upwards [continuous_id.matrix_det.continuousAt.eventually_ne hd] with F hf
  refine ⟨hf,by simp,by simp,fun p => ?_⟩
  rw [one_mul]
  have hk := mul_steps (F*C⁻¹) he p
  rw [mul_assoc F C⁻¹ C,C.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hd),mul_one] at hk
  exact hk

theorem compact_propagation {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X}
    {K : Set Y} (hk : IsCompact K) {B : X × Y → Mat r}
    (hc : ∀ y ∈ K, ContinuousAt B (x,y)) (hp : ∀ y ∈ K, B (x,y) ∈ polarizedFrames w a Q) :
    ∀ᶠ s in 𝓝 x, ∀ y ∈ K, Isotropic w a Q (B (s,y)) → B (s,y) ∈ polarizedFrames w a Q := by
  apply hk.eventually_forall_of_forall_eventually
  intro y hy
  exact (hc y hy).tendsto.eventually (eventually_polarized (hp y hy))

end
end ZilberPink.Coordinates.BoundaryPositivity
