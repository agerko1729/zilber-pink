import ZilberPink.SpinFieldDiscrepancy
import ZilberPink.SpinFieldGlobal

/-!
# Critical points of an arithmetic ternary period map are algebraic
-/

namespace ZilberPink.Fuchsian.SpinSquare.PointField

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open scoped Matrix.Norms.Frobenius
open Matrix AffineLine PlaneVariation
variable {P : Finset ℂ} {V : Variation (model P) 3} {A : ℂ → Mat 3} {C : Realization V A}

open Infinitesimal
theorem arithmetic_zero (h : ArithmeticRegular P A) {i j : Fin 3} {x : ℂ} (hx : x ∉ P)
    (ht : ¬ IsAlgebraic ℚ x) (hz : A x i j = 0) {u : ℂ} (hu : u ∉ P) : A u i j = 0 := by
  obtain ⟨n,q,hq,he⟩ := h
  have h₀ : (q i j).eval x = 0 := by
    rw [he x hx] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ ((poles_ne_zero _ _).mpr hx))
  have hh : q i j = 0 := by
    by_contra hn
    apply ht
    apply algebraic_of_finite_orbit
    refine (Polynomial.finite_setOf_isRoot hn).subset ?_
    rintro _ ⟨σ,rfl⟩
    have hσ : (q i j).map σ.toRingHom = q i j := by
      ext k
      rw [Polynomial.coeff_map]
      exact σ.fix (hq i j k)
    have hk := Polynomial.eval_map_apply (p := q i j) σ.toRingHom x
    rw [hσ,h₀,map_zero] at hk
    exact hk
  rw [he u hu,hh,Polynomial.eval_zero,zero_div]

theorem stationary_iff {F : ℂ → Mat 3} {t : ℂ} {j : Fin 3} (hl : LinearAt A F t) (hd : (F t).det ≠ 0) :
    (∃ c : ℂ, deriv (highColumn j F) t = c • highColumn j F t) ↔ ∀ k ≠ j, A t k j = 0 := by
  rw [equation_high j hl hd]
  have he (c : ℂ) : -((F t)⁻¹ * A t).col j = c • highColumn j F t ↔
      -(A t).col j = c • Pi.single j 1 := by
    have hn : Injective (F t)⁻¹.mulVec := by
      refine (show LeftInverse (F t).mulVec (F t)⁻¹.mulVec from fun u => ?_).injective
      rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
    rw [← hn.eq_iff (a:=-(A t).col j) (b:= c • Pi.single j 1),mulVec_neg,mulVec_smul,mulVec_single_one]
    rfl
  simp only [he]
  constructor
  · rintro ⟨c,hc⟩ k hk
    simpa [Pi.single_apply,hk] using congrFun hc k
  intro h
  refine ⟨-A t j j,funext fun k => ?_⟩
  by_cases hk : k = j
  · simp [hk]
  simp [hk,h _ hk]

theorem active_transcendental (ha : ArithmeticRegular P A) (h : FlatForm.Adapted C (fun _ => 1))
    (hw : V.weight = 0) (hs : Shape V.label) {j : Fin 3} (hj : V.label j = 1)
    (hp : 0 < V.data.p (whole (Space P))) {i : Space P} (ht : ¬ IsAlgebraic ℚ (coord i)) :
    ∀ᶠ u in 𝓝 (coord i), Active C i j u := by
  have hn := (active_near h hw hs hj hp i).mono fun _ hu => hu.self_of_nhds
  have hx := (C.equation_near i).self_of_nhds
  have hk : ∀ c : ℂ, deriv (highColumn j (C.C i)) (coord i) ≠ c • highColumn j (C.C i) (coord i) := by
    intro c hc
    have hh := (stationary_iff hx.2 hx.1).mp ⟨c,hc⟩
    obtain ⟨u,hu⟩ := hn.exists
    have hd (k) (hkj : k ≠ j) : A u k j = 0 :=
      arithmetic_zero ha (coord_notMem i) ht (hh k hkj) hu.marked.1
    obtain ⟨b,hb⟩ := (stationary_iff hu.linear hu.det).mpr hd
    exact hu.ray.moving b hb
  have hc := column_in_top C i j h hs hj
  have hi := hc.self_of_nhds
  have hB := V.polarized _ _ hi.1
  rw [hw] at hB
  have hq : ∀ᶠ t in 𝓝 (coord i), pairing (V.Q i) (highColumn j (C.C i) t) (highColumn j (C.C i) t) = 0 := by
    filter_upwards [hc] with t hu
    exact (V.polarized _ _ hu.1).orthogonal _ _ _ _ hu.2 hu.2 (by omega)
  have h₀ : Active C i j (coord i) := ⟨⟨coord_notMem i,hi⟩,hx.2,hx.1,(agrees_near C i).self_of_nhds,
    hB,hs,analytic_highColumn C i j,highColumn_ne C i j,hi.2,hk,hq⟩
  filter_upwards [eventually_nhdsWithin_iff.mp hn] with u hu
  by_cases he : u = coord i
  · rwa [he]
  exact hu he

end
end ZilberPink.Fuchsian.SpinSquare.PointField
