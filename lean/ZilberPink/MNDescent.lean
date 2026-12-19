import ZilberPink.IntegralSpan
import ZilberPink.MRSpan
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Rational descent of an invertible intertwiner

The space cut out by the intertwining equations is invariant
under field automorphisms. If the determinant is nonzero somewhere
on this space, it is nonzero on an integer combination of the
vectors of a descended basis. The inverse need only be rational.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ}

theorem exists_rationalChange_of_submodule (U : Submodule ℂ (Mat r))
    (hu : ∀ (σ : ℂ ≃+* ℂ) v, v ∈ U → v.map σ ∈ U)
    {B : Mat r} (hB : B ∈ U) (hb : B.det ≠ 0) :
    ∃ e : RationalChange r, e.l ∈ U := by
  classical
  obtain ⟨k, b, _, he, hi⟩ := FixedSpan.integral_basis U hu
  let A (w : Vec k) := ∑ l, w l • b l
  let D : Matrix (Fin r) (Fin r) (MvPolynomial (Fin k) ℂ) :=
    fun i j => ∑ l, MvPolynomial.X l * MvPolynomial.C (b l i j)
  have heval (w : Vec k) : MvPolynomial.eval w D.det = (A w).det := by
    have hh : D.map (MvPolynomial.eval w) = A w := by
      ext i j
      change MvPolynomial.eval w (D i j) = _
      simp [A, D, Matrix.sum_apply]
    exact ((MvPolynomial.eval w).map_det D).trans (congrArg Matrix.det hh)
  let S := Set.range (fun c : ℤ => (c : ℂ))
  have hs : S.Infinite := Set.infinite_range_of_injective Int.cast_injective
  have hx : ∃ w ∈ Set.pi Set.univ (fun _ : Fin k => S), (A w).det ≠ 0 := by
    by_contra! h
    have hz : D.det = 0 := MvPolynomial.funext_set _ (fun _ => hs)
      (fun w hw => by rw [heval, h w hw, map_zero])
    rw [← he] at hB
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hB
    change A w = B at hw
    exact hb (by rw [← hw, ← heval, hz, map_zero])
  obtain ⟨w, hw, ha⟩ := hx
  have hf (σ : ℂ ≃+* ℂ) : (A w).map σ = A w := by
    ext i j
    change σ (A w i j) = A w i j
    simp only [A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    obtain ⟨m, hm⟩ := hw l (Set.mem_univ _)
    obtain ⟨n, hn⟩ := hi l i j
    change (m : ℂ) = w l at hm
    rw [← hm, ← hn, map_mul, map_intCast, map_intCast]
  have hg (σ : ℂ ≃+* ℂ) : (A w)⁻¹.map σ = (A w)⁻¹ := by
    have hh : (A w)⁻¹.map σ = ((A w).map σ)⁻¹ := EndHodge.map_inv σ.toRingHom ha
    rw [hh, hf]
  have hu' := isUnit_iff_ne_zero.mpr ha
  refine ⟨⟨A w, (A w)⁻¹, Matrix.mul_nonsing_inv _ hu', Matrix.nonsing_inv_mul _ hu',
    fun i j => rational_of_fixed (fun σ => congrFun (congrFun (hf σ) i) j),
    fun i j => rational_of_fixed (fun σ => congrFun (congrFun (hg σ) i) j)⟩, ?_⟩
  rw [← he]
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨w, rfl⟩

theorem exists_rational_intertwiner {I : Type*} (P Q : I → RationalChange r)
    {B : Mat r} (hB : B.det ≠ 0) (h : ∀ i, B * (P i).l = (Q i).l * B) :
    ∃ e : RationalChange r, ∀ i, e.l * (P i).l = (Q i).l * e.l := by
  let U : Submodule ℂ (Mat r) :=
    { carrier := {A | ∀ i, A * (P i).l = (Q i).l * A}
      zero_mem' := fun i => by rw [zero_mul, mul_zero]
      add_mem' := fun hx hy i => by rw [add_mul, mul_add, hx i, hy i]
      smul_mem' := fun a _ hx i => by rw [smul_mul_assoc, mul_smul_comm, hx i] }
  have hu (σ : ℂ ≃+* ℂ) (A : Mat r) (ha : A ∈ U) : A.map σ ∈ U := by
    intro i
    rw [← (P i).map_l_aut σ, ← (Q i).map_l_aut σ, ← Matrix.map_mul, ← Matrix.map_mul, ha i]
  exact exists_rationalChange_of_submodule U hu h hB

end ZilberPink.Coordinates
