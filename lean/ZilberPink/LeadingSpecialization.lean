import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finsupp.PWO
import Mathlib.Order.Minimal
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
# Specialization of leading monomials

Choose representatives of the minimal leading exponents of an ideal. If their
leading coefficients survive specialization, their exponents still divide all
the leading monomials in the image. We cancel coefficients that specialize to
zero by S-polynomials. This works over a coefficient ring with zero divisors.
-/

noncomputable section

open MvPolynomial
open scoped MonomialOrder

namespace ZilberPink.Elimination

variable {σ R : Type} [CommRing R] (m : MonomialOrder σ)

private theorem finite_leads [Finite σ] (J : Ideal (MvPolynomial σ R)) :
    ∃ F : Finset (MvPolynomial σ R), (∀ b ∈ F, b ∈ J ∧ b ≠ 0) ∧
      ∀ p ∈ J, p ≠ 0 → ∃ b ∈ F, m.degree b ≤ m.degree p := by
  classical
  let D (a : σ →₀ ℕ) := ∃ p ∈ J, p ≠ 0 ∧ m.degree p = a
  have hf := WellQuasiOrderedLE.finite_of_isAntichain (setOf_minimal_antichain D)
  let A := {a : σ →₀ ℕ // Minimal D a}
  letI : Fintype A := hf.fintype
  have he : ∀ a : A, ∃ p ∈ J, p ≠ 0 ∧ m.degree p = a.val := fun a => a.property.1
  choose b hb hb0 hba using he
  refine ⟨Finset.univ.image b, ?_, ?_⟩
  · intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hb a, hb0 a⟩
  · intro p hp hp0
    obtain ⟨a, ha, hmin⟩ := exists_minimal_le_of_wellFoundedLT D (m.degree p) ⟨p, hp, hp0, rfl⟩
    let i : A := ⟨a, hmin⟩
    exact ⟨b i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, (hba i).le.trans ha⟩

private theorem survives (φ : R →+* ℂ) (p : MvPolynomial σ R)
    (h : φ (m.leadingCoeff p) ≠ 0) :
    map φ p ≠ 0 ∧ m.degree (map φ p) = m.degree p := by
  have hs : m.degree p ∈ (map φ p).support := by
    rw [mem_support_iff, coeff_map]
    exact h
  refine ⟨?_, m.toSyn.injective (le_antisymm ?_ (m.le_degree hs))⟩
  · intro he
    simp [he] at hs
  · exact m.degree_le_iff.mpr (fun a ha => m.le_degree (support_map_subset φ p ha))

theorem sPolynomial_mem {J : Ideal (MvPolynomial σ R)} {p b : MvPolynomial σ R}
    (hp : p ∈ J) (hb : b ∈ J) : m.sPolynomial p b ∈ J :=
  J.sub_mem (J.mul_mem_left _ hp) (J.mul_mem_left _ hb)

theorem sPolynomial_of_dvd {p b : MvPolynomial σ R} (h : m.degree b ≤ m.degree p) :
    m.sPolynomial p b =
      C (m.leadingCoeff b) * p - monomial (m.degree p - m.degree b) (m.leadingCoeff p) * b := by
  rw [MonomialOrder.sPolynomial, tsub_eq_zero_of_le h, monomial_zero']

theorem sPolynomial_lt {p b : MvPolynomial σ R} (h : m.degree b ≤ m.degree p)
    (hne : m.sPolynomial p b ≠ 0) : m.degree (m.sPolynomial p b) ≺[m] m.degree p := by
  simpa only [sup_eq_left.mpr h] using m.degree_sPolynomial_lt_sup_degree hne

private theorem specialized_leads (J : Ideal (MvPolynomial σ R)) (F : Finset (MvPolynomial σ R))
    (hF : ∀ b ∈ F, b ∈ J)
    (hc : ∀ p ∈ J, p ≠ 0 → ∃ b ∈ F, m.degree b ≤ m.degree p)
    (φ : R →+* ℂ) (hφ : ∀ b ∈ F, φ (m.leadingCoeff b) ≠ 0)
    (p : MvPolynomial σ R) (hp : p ∈ J) (hne : map φ p ≠ 0) :
    ∃ b ∈ F, m.degree b ≤ m.degree (map φ p) := by
  have hp0 : p ≠ 0 := fun he => hne (by rw [he, map_zero])
  obtain ⟨b, hb, hle⟩ := hc p hp hp0
  by_cases h : φ (m.leadingCoeff p) = 0
  · have he : map φ (m.sPolynomial p b) = C (φ (m.leadingCoeff b)) * map φ p := by
      rw [sPolynomial_of_dvd m hle, map_sub, map_mul, map_mul, map_C, map_monomial,
        h, monomial_zero, zero_mul, sub_zero]
    have hb0 : (C (φ (m.leadingCoeff b)) : MvPolynomial σ ℂ) ≠ 0 := C_ne_zero.mpr (hφ b hb)
    have hne' : map φ (m.sPolynomial p b) ≠ 0 := he.symm ▸ mul_ne_zero hb0 hne
    have hlt := sPolynomial_lt m hle (fun hz => hne' (by rw [hz, map_zero]))
    obtain ⟨c, hcF, hc'⟩ := specialized_leads J F hF hc φ hφ (m.sPolynomial p b)
      (sPolynomial_mem m hp (hF b hb)) hne'
    rw [he, m.degree_mul hb0 hne, m.degree_C, zero_add] at hc'
    exact ⟨c, hcF, hc'⟩
  · rw [(survives m φ p h).2]
    exact ⟨b, hb, hle⟩
termination_by WellFounded.wrap m.wf.wf (m.toSyn (m.degree p))
decreasing_by exact hlt

/-- Every nonzero member has a leading monomial divisible by that of a nonzero
member of total degree at most `N`. -/
def LeadsBounded (J : Ideal (MvPolynomial σ ℂ)) (N : ℕ) : Prop :=
  ∀ p ∈ J, p ≠ 0 → ∃ q ∈ J, q ≠ 0 ∧ q.totalDegree ≤ N ∧ m.degree q ≤ m.degree p

theorem LeadsBounded.mono {m : MonomialOrder σ} {J : Ideal (MvPolynomial σ ℂ)} {N K : ℕ}
    (h : LeadsBounded m J N) (hl : N ≤ K) : LeadsBounded m J K := by
  intro p hp hp0
  obtain ⟨q, hq, hq0, hN, hd⟩ := h p hp hp0
  exact ⟨q, hq, hq0, hN.trans hl, hd⟩

theorem good_specializations [Finite σ] (J : Ideal (MvPolynomial σ R)) :
    ∃ (N : ℕ) (T : Finset R), (∀ t ∈ T, t ≠ 0) ∧
      ∀ φ : R →+* ℂ, Function.Surjective φ → (∀ t ∈ T, φ t ≠ 0) →
        LeadsBounded m (J.map (map φ)) N := by
  classical
  obtain ⟨F, hF, hc⟩ := finite_leads m J
  refine ⟨F.sup totalDegree, F.image m.leadingCoeff, ?_, ?_⟩
  · intro t ht
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    exact m.leadingCoeff_ne_zero_iff.mpr (hF b hb).2
  · intro φ hφ ht p hp hp0
    have he : ∀ b ∈ F, φ (m.leadingCoeff b) ≠ 0 :=
      fun b hb => ht _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
    obtain ⟨p', hp', rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective φ hφ)).mp hp
    obtain ⟨b, hb, hd⟩ := specialized_leads m J F (fun b hb => (hF b hb).1) hc φ he p' hp' hp0
    obtain ⟨hn, heq⟩ := survives m φ b (he b hb)
    exact ⟨map φ b, Ideal.mem_map_of_mem _ (hF b hb).1, hn,
      (Finset.sup_mono (support_map_subset φ b)).trans (Finset.le_sup (f := totalDegree) hb),
      heq.le.trans hd⟩

end ZilberPink.Elimination
