import ZilberPink.ConeHypersurface
import ZilberPink.GenericFilter
import ZilberPink.MonicFamily
import ZilberPink.PrimeChartLocus

/-!
# Extending a generic fiber equation to a hypersurface in the cone

Monicity gives persistence of every root, even where the fibers
change cardinality. Thus a generic membership test gives containment
of the entire zero set in the closed cone. On the vertical axis
the only possible root is the vertex.
-/

namespace ZilberPink.Coordinates.Cone

open ComplexGerms Filter MvPolynomial Set
open scoped Topology

variable {d : ℕ} (e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1))
  {S : Set (Vec (d + 1))} {q : Polynomial (MvPolynomial (Fin d) ℂ)}

/-- Express the fiber polynomial in the original coordinates. -/
theorem fiber_coordinate_polynomial (q : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ∃ p : MvPolynomial (Fin (d + 1)) ℂ,
      ∀ y w, eval (e (y, w)) p = q.eval₂ (eval y) w := by
  let J : (Vec d × ℂ) →ₗ[ℂ] Vec (d + 1) :=
    { toFun := fun u => Fin.cons u.2 u.1
      map_add' := by
        intro u v
        funext i
        exact Fin.cases rfl (fun j => rfl) i
      map_smul' := by
        intro c u
        funext i
        exact Fin.cases rfl (fun j => rfl) i }
  obtain ⟨p, hp⟩ := linear_pullback (J.comp e.symm.toLinearEquiv.toLinearMap) ((finSuccEquiv ℂ d).symm q)
  refine ⟨p, fun y w => ?_⟩
  rw [hp]
  change eval (J (e.symm (e (y, w)))) _ = _
  rw [e.symm_apply_apply]
  exact PrimeChart.eval_cons w y q

variable (hS : AnalyticCone S) (hm : q.Monic)
  (hg : ∀ x ≠ 0, ∀ᶠ y in generic x, ∀ w, e (y, w) ∈ S ↔ q.eval₂ (eval y) w = 0)
  (hh : ∀ (y : Vec d) (w a : ℂ), a ≠ 0 →
    q.eval₂ (eval (a • y)) (a * w) = a ^ q.natDegree * q.eval₂ (eval y) w)

include hm hh in
/-- A nonzero vertical root would give infinitely many roots
of a monic univariate polynomial. -/
theorem vertical_root_eq_zero {w : ℂ} (hw : q.eval₂ (eval 0) w = 0) : w = 0 := by
  by_contra hn
  let r := q.map (eval 0)
  have hsub : ({0}ᶜ : Set ℂ) ⊆ {z | r.IsRoot z} := by
    intro z hz
    have he := hh 0 w (z / w) (div_ne_zero hz hn)
    rw [smul_zero, div_mul_cancel₀ z hn, hw, mul_zero, Polynomial.eval₂_eq_eval_map] at he
    exact he
  exact (hm.map (eval 0)).ne_zero
    (r.eq_zero_of_infinite_isRoot ((finite_singleton 0).infinite_compl.mono hsub))

include hS hm hg hh in
theorem mem_of_fiber_root {x : Vec d} {w : ℂ} (hw : q.eval₂ (eval x) w = 0) : e (x, w) ∈ S := by
  by_cases hx : x = 0
  · subst x
    rw [vertical_root_eq_zero hm hh hw, Prod.mk_zero_zero, map_zero]
    exact hS.zero_mem
  by_contra h
  have hmem : e ⁻¹' Sᶜ ∈ 𝓝 (x, w) := (hS.isClosed.isOpen_compl.preimage e.continuous).mem_nhds h
  obtain ⟨A, hA, B, hB, hsub⟩ := mem_nhds_prod_iff.mp hmem
  have hr := (PrimeChart.roots_near hm hw hB).filter_mono generic_le_nhds
  have hA' : ∀ᶠ y in generic x, y ∈ A := generic_le_nhds hA
  obtain ⟨y, hy, hyA, z, hzB, hz⟩ := ((hg x hx).and (hA'.and hr)).exists
  exact hsub (show (y, z) ∈ A ×ˢ B from ⟨hyA, hzB⟩) ((hy z).mpr hz)

include hm hg hh in
/-- A monic scaling equation for the generic fibers gives a
nonzero polynomial in the original coordinates. If the cone
is analytic, it contains the full hypersurface. -/
theorem polynomial_of_generic_fibers :
    ∃ p : MvPolynomial (Fin (d + 1)) ℂ, p ≠ 0 ∧
      (∀ y w, eval (e (y, w)) p = q.eval₂ (eval y) w) ∧
      (∀ y (a : ℂ), a ≠ 0 → eval (a • y) p = a ^ q.natDegree * eval y p) ∧
      (AnalyticCone S → {y | eval y p = 0} ⊆ S) := by
  obtain ⟨p, hp⟩ := fiber_coordinate_polynomial e q
  have hne : p ≠ 0 := by
    intro hz
    have hw : q.eval₂ (eval 0) 1 = 0 := by rw [← hp, hz, map_zero]
    exact one_ne_zero (vertical_root_eq_zero hm hh hw)
  refine ⟨p, hne, hp, ?_, ?_⟩
  · intro y a ha
    obtain ⟨⟨x, w⟩, rfl⟩ := e.surjective y
    rw [← map_smul]
    change eval (e (a • x, a * w)) p = _
    rw [hp, hp, hh x w a ha]
  · intro hS y hy
    obtain ⟨⟨x, w⟩, rfl⟩ := e.surjective y
    exact mem_of_fiber_root e hS hm hg hh ((hp x w).symm.trans hy)

include hm hg in
theorem degree_pos_of_full_projection (hd : 0 < d) (hp : projection e S = univ) :
    0 < q.natDegree := by
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨y, hy⟩ := (hg 1 one_ne_zero).exists
  have hym : y ∈ projection e S := by rw [hp]; exact mem_univ _
  obtain ⟨w, hw⟩ := hym
  have hz := (hy w).mp hw
  by_contra! hn
  have hq : q = 1 := by
    have h₀ : q.natDegree = 0 := Nat.eq_zero_of_le_zero hn
    have hc : q.coeff 0 = 1 := h₀ ▸ hm.leadingCoeff
    rw [Polynomial.eq_C_of_natDegree_eq_zero h₀, hc, map_one]
  rw [hq, Polynomial.eval₂_one] at hz
  exact one_ne_zero hz

include hS hm hg hh in
theorem containsHypersurface_of_generic_fibers (hd : 0 < d) (hp : projection e S = univ) :
    ContainsHypersurface S := by
  obtain ⟨p, _, _, hs, hl⟩ := polynomial_of_generic_fibers e hm hg hh
  exact ⟨p, q.natDegree, degree_pos_of_full_projection e hm hg hd hp, hs, hl hS⟩

end ZilberPink.Coordinates.Cone
