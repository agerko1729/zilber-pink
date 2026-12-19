import ZilberPink.JointCuspRegion

/-! # Recovering one-variable pencils and commuting monodromies -/

namespace ZilberPink.Coordinates.JointCusp

open Matrix NormedSpace Set Filter HalfplaneProduct WeightEstimate
open scoped Matrix.Norms.Elementwise Topology

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {T : Fin k → Mat r}

structure Pencils (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (H : Vec k × Vec d → Mat r) (T : Fin k → Mat r) : Prop where
  marked : ∀ x ∈ region k d, MarkedSource w a Q H x
  shift : ∀ x ∈ region k d, ∀ i, H (x.1+Pi.single i 1,x.2) = T i * H x
  real : ∀ i, (T i).map (starRingEnd ℂ) = T i
  isometry : ∀ i u v, pairing Q ((T i).mulVec u) ((T i).mulVec v) = pairing Q u v

theorem Pencils.restrict (h : Pencils w a Q H T) {x : Vec k × Vec d} (hx : x ∈ region k d) (i : Fin k) :
    Shift w a Q (fun t => H (Function.update x.1 i t,x.2)) (T i) := by
  let f := fun t : ℂ => (Function.update x.1 i t,x.2)
  have hf (t : ℂ) (ht : 0 < t.im) : f t ∈ region k d := ⟨update_upper hx.1 i ht,hx.2⟩
  refine ⟨fun t ht => (h.marked _ (hf _ ht)).curve (q := f) ((analytic_update ..).prod analyticAt_const),
    fun t ht => ?_,h.real i,h.isometry i⟩
  rw [update_shift]
  exact h.shift _ (hf _ ht) i

theorem Pencils.commute (h : Pencils w a Q H T) (i j : Fin k) : Commute (T i) (T j) := by
  let b := (base k d).val
  have hb := (base k d).property
  have he (i j : Fin k) : H (b.1 + Pi.single j 1 + Pi.single i 1,b.2) = (T i * T j) * H b := by
    have hm : (b.1 + Pi.single j 1,b.2) ∈ region k d := ⟨shift_mem hb.1 j Complex.one_im,hb.2⟩
    exact (h.shift _ hm i).trans (by rw [h.shift b hb,mul_assoc])
  have hc : (T i * T j) * H b = (T j * T i) * H b := by rw [← he,← he,add_right_comm]
  have hu := isUnit_iff_ne_zero.mpr (h.marked b hb).1.basis
  change T i * T j = T j * T i
  simpa only [mul_nonsing_inv_cancel_right _ _ hu] using congrArg (fun A : Mat r => A * (H b)⁻¹) hc

structure Logs (N : Fin k → Mat r) : Prop where
  nilp : ∀ i, IsNilpotent (N i)
  rational : ∀ i (σ : ℂ ≃+* ℂ), σ.mapMatrix (N i) = N i
  commute : ∀ i j, Commute (N i) (N j)

theorem Pencils.exists_logs {e : Fin k → RationalChange r} (h : Pencils w a Q H (fun i => (e i).l))
    (hi : ∀ i, (e i).integral) :
    ∃ (m : Fin k → ℕ) (N : Fin k → Mat r), (∀ i, 0 < m i) ∧ Logs N ∧
      (∀ i, exp (N i) = (e i).l ^ m i) ∧ ∀ i A, Commute A (e i).l → Commute A (N i) := by
  choose m N hm hn he hc hr using fun i => (h.restrict (base k d).property i).exists_logarithm (hi i)
  exact ⟨m,N,hm,⟨hn,hr,fun i j => hc j _ (hc i _ (h.commute j i)).symm⟩,he,hc⟩

end ZilberPink.Coordinates.JointCusp
