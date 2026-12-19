import ZilberPink.KummerFiber
import ZilberPink.LineApproxPoint

/-!
# The full unramified fiber over a rounded root

There are exactly as many distinct complex lifts
as the degree of the cover. Adjoining any one
costs at most this degree.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Separation

variable {m : ℕ} {q p : Polynomial ℤ} (hq : q.natDegree < m) (hp : ramified p)
    {z : ℂ} (hz : (poly (perturbed m q)).eval z = 0)

include hp

private theorem equation_degree {K : Type} [Field K] [CharZero K] (z : K) :
    (p.map (Int.castRingHom K)-C z).Monic ∧ (p.map (Int.castRingHom K)-C z).natDegree = p.natDegree := by
  have hd := natDegree_map_eq_of_injective (Int.castRingHom K).injective_int p
  have hi : (C z).natDegree < (p.map (Int.castRingHom K)).natDegree := by rw [hd,natDegree_C]; exact hp.2.1
  exact ⟨(hp.1.map _).sub_of_left (degree_lt_degree hi),(natDegree_sub_eq_left_of_natDegree_lt hi).trans hd⟩

theorem field_of_lift (K : CoeffField) [NumberField K] (hK : z ∈ K) {y : ℂ} (hy : (poly p).eval y = z) :
    ∃ (F : CoeffField) (_ : NumberField F), K ≤ F ∧ y ∈ F ∧ Module.finrank ℚ F ≤ Module.finrank ℚ K * p.natDegree := by
  let t : K := ⟨z,hK⟩
  let s := p.map (Int.castRingHom K) - C t
  obtain ⟨hm,hd⟩ := equation_degree hp t
  have he : s.eval₂ (algebraMap K ℂ) y = 0 := by
    unfold s
    rw [eval₂_sub,eval₂_C,← eval_map,Polynomial.map_map,
      Subsingleton.elim ((algebraMap K ℂ).comp (Int.castRingHom K)) (Int.castRingHom ℂ)]
    exact sub_eq_zero.mpr hy
  obtain ⟨J,hJ,hi,hz,hr⟩ := Energy.Characters.Equation.field_of_root hm he
  exact ⟨J,hJ,hi,hz,hd ▸ hr⟩

include hq hz

theorem separable_lifts : (poly p - C z).Separable := by
  have hd : ((perturbed m q).comp p).natDegree ≠ 0 := by
    rw [natDegree_comp,perturbed_degree hq]
    exact mul_ne_zero (by omega) hp.2.1.ne'
  have he := poly_separable (perturbed_irreducible hq hp) hd
  apply he.of_dvd
  obtain ⟨v,hv⟩ := dvd_iff_isRoot.mpr hz
  refine ⟨v.comp (poly p),?_⟩
  rw [poly,map_comp]
  change (poly (perturbed m q)).comp (poly p) = _
  rw [hv,mul_comp,sub_comp,X_comp,C_comp]

theorem exists_lifts :
    ∃ S : Finset ℂ, S.card = p.natDegree ∧ ∀ y, y ∈ S ↔ (poly p).eval y = z := by
  obtain ⟨hm,hd⟩ := equation_degree hp z
  let f := poly p - C z
  let S : Finset ℂ := ⟨f.roots,nodup_roots (separable_lifts hq hp hz)⟩
  refine ⟨S,(IsAlgClosed.splits f).natDegree_eq_card_roots.symm.trans hd,fun y => ?_⟩
  change y ∈ f.roots ↔ _
  rw [mem_roots hm.ne_zero,IsRoot.def,eval_sub,eval_C,sub_eq_zero]

end
end ZilberPink.Precision.LineApprox
