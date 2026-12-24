import ZilberPink.HodgeHeight.Discriminant
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-! # Finiteness for a fixed integral endomorphism ring -/

/-!
## Traces in representations of an integral ring element

A single monic annihilator bounds the eigenvalues in every
representation. No bound on the matrix entries is required.
-/

namespace ZilberPink.Coordinates.HodgeCommutant

open Polynomial
noncomputable section
variable {R : Type*} [Ring R]

theorem integral_trace_bound (d : ℕ) (a : R) (h : IsIntegral ℤ a) :
    ∃ K : ℕ, ∀ f : R →+* Mat d, ‖(f a).trace‖ ≤ K := by
  obtain ⟨p, hp, hpa⟩ := h
  let q := p.map (algebraMap ℤ ℂ)
  let M := ∑ z ∈ q.roots.toFinset, ‖z‖
  obtain ⟨K, hK⟩ := exists_nat_ge ((d:ℝ)*M)
  refine ⟨K, fun f => ?_⟩
  have he : aeval (f a) q = 0 := by
    unfold q
    rw [aeval_map_algebraMap, ←f.toIntAlgHom_apply a, aeval_algHom_apply, aeval_def, hpa, map_zero]
  have hz (z) (h : z ∈ (f a).charpoly.roots) : ‖z‖ ≤ M := by
    have hs := Matrix.mem_spectrum_of_isRoot_charpoly (mem_roots'.mp h).2
    have hh := spectrum.subset_polynomial_aeval (f a) q ⟨z, hs, rfl⟩
    rw [he, spectrum.mem_iff, sub_zero] at hh
    have hr : q.IsRoot z := by
      by_contra hn
      exact hh ((isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ (Mat d)))
    exact Finset.single_le_sum (f:=fun y : ℂ => ‖y‖) (fun _ _ => norm_nonneg _)
      (Multiset.mem_toFinset.mpr ((mem_roots (hp.map _).ne_zero).mpr hr))
  rw [Matrix.trace_eq_sum_roots_charpoly]
  refine (norm_multiset_sum_le _).trans (le_trans ?_ hK)
  have ht := Multiset.sum_le_card_nsmul ((f a).charpoly.roots.map norm) M (by
    rintro _ hy
    obtain ⟨z, hz', rfl⟩ := Multiset.mem_map.mp hy
    exact hz z hz')
  simpa only [Multiset.card_map, ←(IsAlgClosed.splits (f a).charpoly).natDegree_eq_card_roots,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, nsmul_eq_mul] using ht

theorem finite_trace_bound [Module.Finite ℤ R] (d : ℕ) (a : R) :
    ∃ K : ℕ, ∀ f : R →+* Mat d, ‖(f a).trace‖ ≤ K :=
  integral_trace_bound d a (IsIntegral.of_finite ℤ a)

end
end ZilberPink.Coordinates.HodgeCommutant

/-! # Uniform discriminants for quotients of a fixed integral ring -/

namespace ZilberPink.Coordinates.HodgeCommutant

open EndHodge Set
noncomputable section
variable {r : ℕ}

/-- Integral endomorphisms commuting with the given conjugation action. -/
def order (G : Set (Mat r)) : Subring (Mat (r*r)) :=
  ((Int.castRingHom ℂ).mapMatrix.range ⊓ Subring.centralizer (action '' G)).copy (integralCommutant G) (by
    ext Y
    constructor
    · rintro ⟨hy, hc⟩
      choose A hA using hy
      exact ⟨⟨A, Matrix.ext hA⟩, by rintro _ ⟨T, hT, rfl⟩; exact hc T hT⟩
    · rintro ⟨⟨A, rfl⟩, hc⟩
      exact ⟨fun i j => ⟨A i j, rfl⟩, fun T hT => hc _ ⟨T, hT, rfl⟩⟩)

instance order_finite (G : Set (Mat r)) : Module.Finite ℤ (order G) := by
  obtain ⟨n, _, Y, _, _, hs, _⟩ := integral_basis G
  letI := Module.Finite.span_of_finite ℤ (finite_range Y)
  let f := (order G).subtype.toAddMonoidHom.toIntLinearMap
  exact Module.Finite.of_injective (f.codRestrict (Submodule.span ℤ (range Y)) (fun x => hs x.property))
    (fun _ _ h => Subtype.ext (congrArg (Submodule.span ℤ (range Y)).subtype h))

/-- In fixed ambient rank, surjections from one ring finite over ℤ give
a uniform bound even as the representation defining the trace varies. -/
theorem discriminant_bound_of_quotient (R : Type*) [Ring R] [Module.Finite ℤ R] (r : ℕ) :
    ∃ C : ℕ, ∀ G : Set (Mat r), (∃ f : R →+* order G, Function.Surjective f) → discriminant G ≤ C := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℤ) (M := R)
  choose K hK using fun p : Fin n × Fin n => finite_trace_bound (r*r) (s p.1 * s p.2)
  obtain ⟨H, hH⟩ := Finite.bddAbove_range K
  let N := r*r*(r*r)
  refine ⟨N.factorial * (1+H)^N, ?_⟩
  rintro G ⟨f, hf⟩
  let g := (order G).subtype.comp f
  let L := g.toAddMonoidHom.toIntLinearMap
  let S := range (L ∘ s)
  have hS : integralCommutant G ⊆ Submodule.span ℂ S := by
    have hle : Submodule.span ℤ S ≤ (Submodule.span ℂ S).restrictScalars ℤ :=
      Submodule.span_le.mpr Submodule.subset_span
    intro Y hY
    obtain ⟨a, ha⟩ := hf ⟨Y, hY⟩
    apply hle
    rw [show S = L '' range s from range_comp _ _, ← Submodule.map_span, hs]
    exact ⟨a, Submodule.mem_top, congrArg Subtype.val ha⟩
  let m := Module.finrank ℂ (Submodule.span ℂ S)
  obtain ⟨Y, hy, he, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  choose p hp using hy
  have hY (i) : Y i ∈ integralCommutant G := (hp i) ▸ (f (s (p i))).property
  have hb (i j) : ‖gram Y i j‖ ≤ (H:ℝ) := by
    change ‖(Y i * Y j).trace‖ ≤ _
    rw [← hp i, ← hp j]
    change ‖(g (s (p i)) * g (s (p j))).trace‖ ≤ _
    rw [← map_mul]
    exact (hK (p i, p j) g).trans (Nat.cast_le.mpr (hH ⟨_, rfl⟩))
  have hd : ‖(gram Y).det‖ ≤ (m.factorial * H^m : ℕ) := by
    simpa only [Fintype.card_perm, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow] using
      JointCusp.StepFrame.det_bound hb
  have hm : m ≤ N := by simpa [m, N, Mat, Module.finrank_matrix] using hi.fintype_card_le_finrank
  exact (Nat.cast_le.mp ((discriminant_le Y hY hi (he.symm ▸ hS)).trans hd)).trans
    (Nat.mul_le_mul (Nat.factorial_le hm) ((Nat.pow_le_pow_left (show H ≤ 1+H by omega) _).trans
      (Nat.pow_le_pow_right (by positivity) hm)))

end
end ZilberPink.Coordinates.HodgeCommutant

/-!
## Finiteness for a fixed integral endomorphism ring

No identification of the rational Hodge groups, polarizations, or
traces between different points is required. The source ring can
be any unital ring that is finitely generated as an abelian group.
-/

namespace ZilberPink.Coordinates.Variation
open Set
variable {M : ModelObj} {r : ℕ} (V : Variation M.M r)
    (R : Type*) [Ring R] [Module.Finite ℤ R]

/-- Some point of maximal group dimension has its integral Hodge
endomorphism ring of End(V) as a unital quotient of R. -/
def orderQuotients : Set (Subvariety M.X) :=
  {Z | ∃ x ∈ (Z : Set M.X), V.dimPointLie x = V.data.g Z ∧
    ∃ f : R →+* HodgeCommutant.order (V.markedGroup x x), Function.Surjective f}

private theorem height_of_orderQuotients :
    ∃ H : ℕ, ∀ Z ∈ V.orderQuotients (M := M) R, V.intrinsicHeight Z ≤ H := by
  obtain ⟨C, e, hC⟩ := V.intrinsicHeight_le_discriminant (M := M)
  obtain ⟨N, hN⟩ := HodgeCommutant.discriminant_bound_of_quotient R r
  refine ⟨C*N^e, ?_⟩
  rintro Z ⟨x, hx, hm, hf⟩
  exact (hC hx hm).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hN _ hf) _))

/-- There are only finitely many special subvarieties with a
prescribed abstract integral endomorphism ring on End(V).
Surjective images of one fixed ring work as well. -/
theorem finite_special_orderQuotients : (V.data.special ∩ V.orderQuotients (M := M) R).Finite := by
  obtain ⟨H, h⟩ := V.height_of_orderQuotients (M := M) R
  exact (V.finite_special_height M.smooth H).subset fun _ hx => ⟨hx.1, h _ hx.2⟩

/-- The same assertion holds for the optima of each closed input. -/
theorem finite_optima_orderQuotients {A : Set M.X} (hA : IsClosed A) :
    (optima V.data.e (inside A) ∩ V.orderQuotients (M := M) R).Finite := by
  obtain ⟨H, h⟩ := V.height_of_orderQuotients (M := M) R
  exact (V.finite_optima_height M.smooth hA H).subset fun _ hx => ⟨hx.1, h _ hx.2⟩

end ZilberPink.Coordinates.Variation
