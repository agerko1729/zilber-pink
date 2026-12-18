import ZilberPink.RealGroupOrbit
import ZilberPink.ChosenPolarization

/-!
# Changes of marking on real flag orbits

A rational change carrying one group into another also maps
the real paths starting at the identity. Its action takes a
whole flag orbit into the orbit of any translated member.
-/

namespace ZilberPink.Coordinates

open Set

variable {r : ℕ} {a : Fin r → ℤ} {G H : Set (Mat r)} {A B C D : Mat r}

theorem mem_orbitFrames_of_step_eq (hA : A.det ≠ 0) (he : ∀ p, step a A p = step a B p)
    (hB : B ∈ orbitFrames a G C) : A ∈ orbitFrames a G C := by
  obtain ⟨_, T, ht, hf⟩ := hB
  exact ⟨hA, T, ht, fun p => (he p).trans (hf p)⟩

namespace RationalChange

variable (e : RationalChange r)

theorem maps_realIdentityGroup (h : MapsTo e.act G H) :
    MapsTo e.act (realIdentityGroup G) (realIdentityGroup H) := by
  have hl (f : RationalChange r) : f.l.map (starRingEnd ℂ) = f.l := by
    ext i j
    obtain ⟨q, hq⟩ := f.l_rat i j
    simp [← hq]
  have hv : e.v.map (starRingEnd ℂ) = e.v := hl e.reverse
  have hc : Continuous e.act := (continuous_const.mul continuous_id).mul continuous_const
  intro T ht
  have hm := JoinedIn.map ht hc
  rw [act_one] at hm
  refine hm.mono ?_
  rintro _ ⟨X, hx, rfl⟩
  exact ⟨h hx.1, by rw [act, Matrix.map_mul, Matrix.map_mul, hl, hx.2, hv]⟩

theorem mem_real_orbit_mul (h : MapsTo e.act G H) (hA : A ∈ orbitFrames a (realIdentityGroup G) B) :
    e.l * A ∈ orbitFrames a (realIdentityGroup H) (e.l * B) := by
  obtain ⟨hd, T, hT, he⟩ := hA
  have hu : e.act T * (e.l * B) = e.l * (T * B) := by
    unfold act
    rw [mul_assoc, ← mul_assoc e.v, e.vl, one_mul, mul_assoc]
  refine ⟨by rw [Matrix.det_mul]; exact mul_ne_zero e.det_left_ne_zero hd,
    e.act T, e.maps_realIdentityGroup h hT, fun p => ?_⟩
  rw [hu]
  exact step_mul_congr e.l (he p)

/-- A single flag in the target orbit suffices to identify the
target orbit of every translated flag. -/
theorem maps_real_orbit_of_meeting (hG : RationalGroup G) (hH : RationalGroup H)
    (h : MapsTo e.act G H) (hB : B.det ≠ 0)
    (hc : C ∈ orbitFrames a (realIdentityGroup G) B)
    (hd : e.l * C ∈ orbitFrames a (realIdentityGroup H) D) :
    MapsTo (e.l * ·) (orbitFrames a (realIdentityGroup G) B) (orbitFrames a (realIdentityGroup H) D) := by
  rw [← hG.orbitFrames_eq_of_mem_real hB hc]
  exact fun _ ht => hH.mem_real_orbit_trans (e.mem_real_orbit_mul h ht) hd

variable {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem mul_mem_polarizedFrames
    (hQ : ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hA : A ∈ polarizedFrames w a Q) : e.l * A ∈ polarizedFrames w a Q := by
  obtain ⟨hd, C, hC, hc⟩ := hA
  exact ⟨by rw [Matrix.det_mul]; exact mul_ne_zero e.det_left_ne_zero hd,
    e.l * C, hC.of_rational_isometry hC e hQ, fun p => step_mul_congr e.l (hc p)⟩

/-- The action on polarized frames by left multiplication. -/
noncomputable def moveFrame
    (hQ : ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (A : polarizedFrames w a Q) : polarizedFrames w a Q :=
  ⟨e.l * A.val, e.mul_mem_polarizedFrames hQ A.property⟩

end RationalChange
end ZilberPink.Coordinates
