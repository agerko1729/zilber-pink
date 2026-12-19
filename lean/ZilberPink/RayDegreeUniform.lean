import ZilberPink.RayDegreeTests

/-!
# From polynomial ray tests to a uniform estimate for every relative rate
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

open Tower
variable {k d : ℕ} {f : Expr k d} {ν : Index k → ℤ} {R D δ : ℝ}
  {v : ℕ → ℝ} {E : Set (Index k)}

/-- A polynomial in heights, with real analytic coefficients near
    the corner. Several terms may have the same exponent. -/
def Polynomial (f : Expr k d) (R : ℝ) : Prop :=
  ∃ (A : Type) (S : Finset A) (p : A → Ex k) (c : A → Args k d → ℂ),
    regular S c R ∧ ∀ x Y, f x Y = value S p (fun a => c a x) Y

/-- A variant of the extrapolation argument of Bakker, Klingler
    and Tsimerman, Lemma 4.5. The constants on individual rays
    need not be uniform. -/
theorem Tests.bound (h : Tests f ν R D δ v E) (hf : Polynomial f R) (hR : 0 ≤ R)
    (hδ : 0 < δ) (hv : Tendsto v atTop atTop) : Bound f ν R E := by
  obtain ⟨A,S,p,c,ha,hf⟩ := hf
  obtain ⟨ε,M,he,hM,hc⟩ := ha.bounded
  obtain ⟨N,hd⟩ := possible S p ν
  obtain ⟨B,hB,hD,hb⟩ := threshold he N D
  refine ⟨B,(S.card:ℝ)*M+1,min ε δ,hB,by positivity,lt_min he hδ,?_⟩
  intro T ht hw hE y hy z hz u hu
  let x := arg z u
  have hY : Y z = height y T := funext hz.heights
  have hs : OnStrip z R B := ⟨hz.width,by rw [hY]; exact height_ge hy⟩
  have hx : x ∈ box k d R ε := hs.box hR (by linarith) (hb B le_rfl).1 (le_min_iff.mp hu).1
  have hy' := admissible_mono hy hB.le
  rw [hf,hY]
  refine (estimate S p _ (fun I a => c a (freeze I x)) ht hy' hv hd ?_
    (fun a h => (hc a h x hx).1) ?_).trans ?_
  · intro a _ I hh m hm
    obtain ⟨hh',hν⟩ := crossing_spec hh
    have hI : I.Nonempty := by
      rcases hw with hw | hw
      · apply Finset.nonempty_iff_ne_empty.mpr
        rintro rfl
        simp only [deg,Finset.sum_empty,Nat.cast_zero] at hν
        exact (not_lt_of_ge hw) hν
      exact hw _ hh'
    obtain ⟨L,hL⟩ := h _ (hE _ hh') hI z ⟨hs.1,fun i => hD.trans (hs.2 i)⟩ u (le_min_iff.mp hu).2 m hm
    exact ⟨L,by simpa only [hf,hY] using hL⟩
  · intro a ha' I hh
    have hi := (crossing_spec hh).1
    have hi' := face_height hy hi
    have hyI : 0 ≤ y I := by linarith
    have hm := (hc a ha' x hx).2 _ (freeze_box I hx)
    have hp := freeze_dist z u I hyI (by
      intro i hi'
      rw [hz.heights i]
      exact (crossing_height hy' hi).2.2 _ hi')
    calc
      _ ≤ (M * Real.exp (-y I)) * y I^N := mul_le_mul_of_nonneg_right
        (hm.trans (mul_le_mul_of_nonneg_left hp hM.le)) (pow_nonneg hyI _)
      _ ≤ M := by rw [mul_assoc]; exact mul_le_of_le_one_right hM.le (hb _ hi').2
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (factor_pos _ hy' zero_lt_one).le
end
end ZilberPink.Coordinates.JointCusp.RayDegree
