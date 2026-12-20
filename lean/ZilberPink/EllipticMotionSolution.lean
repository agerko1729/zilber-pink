import ZilberPink.EllipticMotionRegular
import ZilberPink.OGProduct

/-!
# Conjugation of Taylor coefficients for ordinary linear systems at conjugate centers
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Infinitesimal Matrix PathCover DiskFlow LogDegree OrbitDescent.Jet PlaneVariation FilteredLine.LineJet
namespace EllipticMotion
variable {x u : ℂ} {P : Finset ℂ} {σ : ArithmeticAut}

variable {r : ℕ} {A U : ℂ → Mat r}

theorem shifted_entries (hU : ∀ᶠ t in 𝓝 x, LinearAt A U t) :
    AnalyticEntries (fun t => U (x+t)) :=
  fun i j => (LogDegree.analytic_entry (Infinitesimal.analytic_of_linear hU) i j).comp_of_eq
    (analyticAt_const.add analyticAt_id) (add_zero x)

theorem shifted_eq (hU : ∀ᶠ t in 𝓝 x, LinearAt A U t) (i j : Fin r) :
    deriv (fun t => U (x+t) i j) =ᶠ[𝓝 0] (fun t => (A (x+t) * U (x+t)) i j) := by
  filter_upwards [(translate x).eventually hU] with t ht
  let E : Mat r →ₗ[ℂ] ℂ := Matrix.entryLinearMap ℂ ℂ i j
  have h := E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (x+t) ht
  exact ((h.comp t ((hasDerivAt_id' t).const_add x)).deriv).trans (mul_one _)

theorem linear_pair (ha : Regular P A) (hx : x ∉ P) (hU : ∀ᶠ t in 𝓝 x, LinearAt A U t)
    {W : ℂ → Mat r} (hW : ∀ᶠ t in 𝓝 (σ x), LinearAt (conjugate σ A) W t)
    (he : σ.toRingHom.mapMatrix (U x) = W (σ x)) (i j : Fin r) :
    GermPair σ (fun t => U (x+t) i j) (fun t => W (σ x+t) i j) := by
  have h := regular_pair ha hx σ
  have hu := shifted_entries hU
  have hw := shifted_entries hW
  have ht (n : ℕ) : ConjugateOrder σ (fun t => U (x+t)) (fun t => W (σ x+t)) n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i j
      cases n with
      | zero =>
        simp only [iteratedDeriv_zero,add_zero]
        exact congrArg (fun T : Mat r => T i j) he
      | succ n =>
        rw [iteratedDeriv_succ',iteratedDeriv_succ',(shifted_eq hU i j).iteratedDeriv_eq n,
          (shifted_eq hW i j).iteratedDeriv_eq n]
        exact conjugate_product_order (A:=fun t => A (x+t)) (B:=fun t => conjugate σ A (σ x+t))
          n (fun i j => (h i j).left) (fun i j => (h i j).right) hu hw
          (fun m _ i j => (h i j).derivatives m) (fun m hm => ih m (Nat.lt_succ_of_le hm)) i j
  exact ⟨hu i j,hw i j,fun n => ht n i j⟩

theorem exists_conjugate (ha : Regular P A) (hx : x ∉ P) (hU : ∀ᶠ t in 𝓝 x, LinearAt A U t)
    (hN : (U x).det ≠ 0) (σ : ArithmeticAut) :
    ∃ W : ℂ → Mat r, (∀ᶠ t in 𝓝 (σ x), LinearAt (conjugate σ A) W t) ∧ (W (σ x)).det ≠ 0 ∧
      ∀ i j, GermPair σ (fun t => U (x+t) i j) (fun t => W (σ x+t) i j) := by
  have hy : σ x ∉ P.image σ := by simpa only [Finset.mem_image,σ.injective.eq_iff,exists_eq_right] using hx
  obtain ⟨G,hG,hf⟩ := exists_fundamental (analytic_conjugates ha σ _ hy)
  let K := σ.toRingHom.mapMatrix (U x)
  let W := fun z => G z * K
  have hW : ∀ᶠ t in 𝓝 (σ x), LinearAt (conjugate σ A) W t :=
    hf.mono fun t ht => (ht.2.mul_const K).congr_deriv (mul_assoc ..)
  have he : W (σ x) = K := by simp only [W,hG,one_mul]
  refine ⟨W,hW,?_,linear_pair ha hx hU hW he.symm⟩
  rw [he,show K = σ.toRingHom.mapMatrix (U x) from rfl,← RingHom.map_det]
  exact (map_ne_zero σ).mpr hN
end EllipticMotion
end
end ZilberPink.Fuchsian
