import ZilberPink.ConductorPower
import ZilberPink.ConductorEstimate
import ZilberPink.ClusterSet
import ZilberPink.CycloPush

/-!
# A pencil of bounded Mahler measure and arbitrary large degree
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

open Separation Filter
open CycloSpecialization (equation)

structure Pencil (E : CoeffField) (m N : ℕ) (t : ℂ) (r A : ℝ) where
  Q : Polynomial (𝓞 E)
  R : Polynomial ℤ
  monic : Q.Monic
  degree : Q.natDegree = m*N
  irreducible : Irreducible (embed Q)
  denom : R ≠ 0
  low : R.natDegree < m*N
  band : ∀ u : ℂ, ‖u‖ ≤ 1 → Band (view (embed Q)-C u*poly R) t r (A^12) N
  measures : ∀ (σ : E →+* ℂ) (u : ℂ), ‖u‖ ≤ 1 → (Q.map (coeffMap σ)-C u*poly R).mahlerMeasure ≤ (A^N)^17

variable {E : CoeffField} {m N : ℕ} {t : ℂ} {r A : ℝ}

namespace Pencil
variable (P : Pencil E m N t r A)

abbrev num := embed P.Q
abbrev den := P.R.map (Int.castRingHom E)

theorem num_degree : P.num.natDegree = m*N := (P.monic.natDegree_map _).trans P.degree

theorem den_degree : P.den.natDegree < P.num.natDegree :=
  natDegree_map_le.trans_lt (P.low.trans_eq P.num_degree.symm)

theorem den_nonzero : P.den ≠ 0 := by
  intro h
  exact P.denom ((Polynomial.map_injective (Int.castRingHom E) Int.cast_injective)
    (h.trans (Polynomial.map_zero _).symm))

theorem equation_eq (u : ℂ) : equation P.num P.den u = view (embed P.Q)-C u*poly P.R := by
  have he : P.den.map (algebraMap E ℂ) = poly P.R := by
    unfold den
    rw [Polynomial.map_map,Subsingleton.elim ((algebraMap E ℂ).comp (Int.castRingHom E)) (Int.castRingHom ℂ)]
  unfold equation
  rw [he]
end Pencil

theorem Data.exists_pencil (h : Data m t r A) [NumberField E] (hg : Gaussian.field ≤ E) :
    ∀ᶠ N : ℕ in atTop, Nonempty (Pencil E (m+2) N t r A) := by
  obtain ⟨P,hP,hp⟩ := exists_prime E
  obtain ⟨c,hc,hc'⟩ := exists_local_generator P hP (k:=2) (by decide) hp
  obtain ⟨J,hJ,hJ'⟩ := exists_I hg
  let φ := Plane.base E
  have hv := tendsto_pow_atTop_atTop_of_one_lt (by linarith [h.2.2.1.large] : 1 < A)
  have he : ∀ᶠ N : ℕ in atTop, ∀ σ : E →+* ℂ, ‖coeffMap σ c‖ ≤ A^N :=
    eventually_all.mpr fun σ => hv.eventually (eventually_ge_atTop _)
  filter_upwards [he,hv.eventually (eventually_ge_atTop (2*((2:ℕ):ℝ)^2+1)),
    eventually_gt_atTop 0] with N he hk hn
  let M := (m+2)*N
  obtain ⟨q,s,f,hd,hf,hf',hb⟩ := h.round_pencil (c:=c) φ hJ' hn (k:=2) (by decide) hk
  let Q := perturb M c 2 (gaussianPoly J q s)
  have hM : 2 ≤ M := (show 2 ≤ m+2 by omega).trans (Nat.le_mul_of_pos_right _ hn)
  have hi : Irreducible (embed Q) := by
    simpa [embed,Q] using perturb_irreducible (k:=2) hd hP hM hc hc' hp (ramified_pow P (n:=1) zero_lt_one)
  refine ⟨⟨Q,f,perturb_monic hd,perturb_degree hd,hi,hf,hf',fun u hu => ?_,fun σ u hu => ?_⟩⟩
  · rw [Plane.view_embed]
    exact (hb u hu).1
  exact family_bound (times h.2.2.1 hn) φ hJ hJ' (he (algebraMap E ℂ)) hd hf'
    (fun v hv => (hb v hv).2) (coeffMap σ) (he σ) u hu

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
