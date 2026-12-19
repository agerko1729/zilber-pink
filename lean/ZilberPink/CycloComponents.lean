import ZilberPink.CycloScaled
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Propagation over an irreducible plane equation

A common zero above every parameter outside a
finite exceptional set forces a common factor.
Irreducibility is only required over the
coefficient field.
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

theorem common_root {f g : Polynomial ℂ} {n : ℕ} (hf : f ≠ 0) (hg : g.natDegree ≤ n) :
    f.resultant g f.natDegree n = 0 ↔ ∃ x, f.eval x = 0 ∧ g.eval x = 0 := by
  rw [resultant_eq_prod_eval _ _ _ hg (IsAlgClosed.splits _),mul_eq_zero,
    or_iff_right (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf)),Multiset.prod_eq_zero_iff,Multiset.mem_map]
  simp only [mem_roots hf,IsRoot.def]

variable {E : CoeffField} {F G : Polynomial (Polynomial E)}

theorem dvd_of_resultant (hm : F.Monic) (hi : Irreducible F)
    (h : F.resultant G F.natDegree G.natDegree = 0) : F ∣ G := by
  let K := FractionRing (Polynomial E)
  let φ := algebraMap (Polynomial E) K
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  apply (map_dvd_map φ hφ hm).mp
  have hi' : Irreducible (F.map φ) := hm.irreducible_iff_irreducible_map_fraction_map.mp hi
  by_contra! hn
  have hh := resultant_ne_zero (F.map φ) (G.map φ) (hi'.coprime_iff_not_dvd.mpr hn)
  rw [natDegree_map_eq_of_injective hφ,natDegree_map_eq_of_injective hφ,resultant_map_map,h,map_zero] at hh
  exact hh rfl

theorem propagate {R : Polynomial E} (hr : R ≠ 0) (hm : F.Monic) (hi : Irreducible F)
    (h : ∀ x : ℂ, R.eval₂ (algebraMap E ℂ) x ≠ 0 →
      ∃ y, (atValue F x).eval y = 0 ∧ (atValue G x).eval y = 0) : F ∣ G := by
  let Q := F.resultant G F.natDegree G.natDegree
  have h₀ : (R*Q).map (algebraMap E ℂ) = 0 := by
    apply Polynomial.funext
    intro x
    rw [eval_map,eval₂_mul,eval_zero]
    rcases eq_or_ne (R.eval₂ (algebraMap E ℂ) x) 0 with he|he
    · rw [he,zero_mul]
    have hd : (atValue F x).natDegree = F.natDegree := hm.natDegree_map _
    have hv := (common_root (hm.map (eval₂RingHom (algebraMap E ℂ) x)).ne_zero
      (show (atValue G x).natDegree ≤ G.natDegree from natDegree_map_le)).mpr (h x he)
    change (atValue F x).resultant (atValue G x) (atValue F x).natDegree G.natDegree = 0 at hv
    rw [hd,atValue,atValue,resultant_map_map] at hv
    exact mul_eq_zero_of_right _ hv
  have he : R*Q = 0 := (Polynomial.map_injective _ (algebraMap E ℂ).injective) (h₀.trans (Polynomial.map_zero _).symm)
  exact dvd_of_resultant hm hi ((mul_eq_zero.mp he).resolve_left hr)

theorem root_of_dvd {x y : ℂ} (hd : F ∣ G) (h : (atValue F x).eval y = 0) :
    (atValue G x).eval y = 0 := by
  obtain ⟨U,rfl⟩ := hd
  unfold atValue at h ⊢
  rw [Polynomial.map_mul,eval_mul,h,zero_mul]

end
end ZilberPink.CycloSpecialization
