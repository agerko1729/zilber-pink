import ZilberPink.SpinJetActive
import ZilberPink.TernaryRigidity.Cone
import ZilberPink.TernaryRigidity.HalfTurns
import ZilberPink.TernaryRigidity.Monodromy

/-!
# Rational and dyadic half-turns

The action on the rational axes in a real neighborhood is projective.
-/

namespace ZilberPink.HalfTurns
open Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L]
    (h : K →+* L) (Q : M3 K) (a b : V3 K)

theorem map_polar : polar (Q.map h) (h ∘ a) (h ∘ b) = h (polar Q a b) := by
  simp [polar, Matrix.toBilin'_apply', mulVec, dotProduct, map_sum, map_mul]

theorem map_turn : (turn Q a).map h = turn (Q.map h) (h ∘ a) := by
  simp only [turn, negCovector, map_polar]
  ext i j
  by_cases e : i = j <;> simp [vecMulVec, e, map_ofNat, mulVec, dotProduct, map_sum, map_mul]

abbrev castV (K : Type) [Field K] [CharZero K] (u : V3 ℚ) : V3 K := fun i => (u i : K)
abbrev castQ (K : Type) [Field K] [CharZero K] (Q : M3 ℚ) := Q.map (algebraMap ℚ K)

variable [CharZero K]

theorem cast_pair (Q : M3 ℚ) (u v : V3 ℚ) :
    polar (castQ K Q) (castV K u) (castV K v) = ((polar Q u v : ℚ) : K) :=
  map_polar (algebraMap ℚ K) Q u v

theorem cast_turn (Q : M3 ℚ) (a : V3 ℚ) : castQ K (turn Q a) = turn (castQ K Q) (castV K a) :=
  map_turn (algebraMap ℚ K) Q a

end
end ZilberPink.HalfTurns

namespace ZilberPink.Fuchsian.SpinSquare
open HalfTurns Matrix Coordinates RiemannCover AffineLine PathCover
noncomputable section
def asChange (Q : M3 ℚ) (a : V3 ℚ) (h : polar Q a a ≠ 0) : RationalChange 3 := by
  let A := castQ ℂ (turn Q a)
  have hs : A*A=1 := by simp only [A, castQ,←Matrix.map_mul, turn_sq _ _ h]; simp
  have hr : ∀ i j, ∃ v : ℚ, (v : ℂ) = A i j := fun i j => ⟨turn Q a i j, rfl⟩
  exact ⟨A, A, hs, hs, hr, hr⟩

theorem asChange_isom {Q : M3 ℚ} {a : V3 ℚ} (h : polar Q a a ≠ 0) (hQ : Q.transpose = Q) :
    Isom Q (asChange Q a h) := by
  apply (pairing_isometry_iff Q Q _).mpr
  change (castQ ℂ (turn Q a)).transpose * castQ ℂ Q * castQ ℂ (turn Q a) = _
  rw [cast_turn]
  apply turn_preserves
  · rw [cast_pair]; exact_mod_cast h
  exact congrArg (castQ ℂ) hQ

end
end ZilberPink.Fuchsian.SpinSquare

/-!
## Half-turns in a common projective chart

A nearby isometric involution determines its axis. Reverse-word
relations preserve incidence where the rational axes are mutually
nonorthogonal. This gives a projective chart locally, with an
eventual equality for each rational axis separately
-/

namespace ZilberPink.HalfTurns
open Matrix Filter
open scoped Topology
noncomputable section

section
variable {K : Type} [Field K] (Q : M3 K) (a : V3 K)

theorem turn_parallel (t : K) (ht : t ≠ 0) : turn Q (t • a) = turn Q a := by
  refine Matrix.ext_iff_mulVec.mpr fun x => ?_
  rw [turn_apply, turn_apply]
  by_cases h : polar Q a a = 0
  · simp [spin, coeff, map_smul, LinearMap.smul_apply, h]
  exact parallel _ _ _ ht h x

theorem parallel_of_turn_eq [CharZero K] (b : V3 K) (ha : polar Q a a ≠ 0)
    (he : turn Q a = turn Q b) : ∃ t : K, t ≠ 0 ∧ a = t • b := by
  let t := (2:K)⁻¹ * coeff (polar Q) b a
  have h : a = t • b := by
    calc
      a = axis a (turn Q b) := he ▸ (axis_turn Q a ha).symm
      _ = t • b := by rw [axis, turn_apply, spin, add_comm, sub_add_cancel, smul_smul]
  exact ⟨t, fun ht => ha (by rw [h, ht, zero_smul, map_zero]), h⟩

theorem turn_mulVec (M : M3 K) (h : M.transpose * Q * M = Q) :
    turn Q (M.mulVec a) * M = M * turn Q a := by
  refine Matrix.ext_iff_mulVec.mpr fun x => ?_
  simp only [←mulVec_mulVec, turn_apply, spin, mulVec_sub, mulVec_smul, coeff,←polar_transport, h]
end

variable {K I : Type} [NontriviallyNormedField K] [CharZero K]
  {v : V3 ℝ} {U : Set (V3 ℝ)} {l : Filter I} (S : M3 ℚ) (T : V3 ℚ → I → M3 K)

local notation "Q" => castQ K S

theorem turn_chart (hv : v ≠ 0) (hU : U ∈ 𝓝 v) (hS : S.det ≠ 0)
    (hpair : ∀ a b, Cone.real a ∈ U → Cone.real b ∈ U → polar S a b ≠ 0)
    (hT : ∀ a, Cone.real a ∈ U → Perturb Q l (castVec K a) (T a))
    (hr : ∀ a b c, Cone.real a ∈ U → Cone.real b ∈ U → Cone.real c ∈ U → Dependent a b c →
      ∀ᶠ i in l, T a i * T b i * T c i = T c i * T b i * T a i)
    (hp : ∀ a b, Cone.real a ∈ U → Cone.real b ∈ U → a ≠ 0 → b ≠ 0 →
      (∃ t : ℚ, 0 < t ∧ a = t • b) → ∀ᶠ i in l, T a i = T b i) :
    ∃ A : I → M3 K, (∀ᶠ i in l, (A i).det ≠ 0) ∧ ∃ W ∈ 𝓝 v, W ⊆ U ∧
      ∀ a : V3 ℚ, Cone.real a ∈ W → ∀ᶠ i in l,
        let y := (A i).mulVec (castVec K a)
        polar Q y y ≠ 0 ∧ T a i = turn Q y := by
  have hq : (castQ K S).det ≠ 0 := by
    change ((algebraMap ℚ K).mapMatrix S).det ≠ 0
    rwa [←RingHom.map_det, map_ne_zero]
  let B a i := axis (castVec K a) (T a i)
  have he a (ha : Cone.real a ∈ U) := nearby Q _ (hT a ha).norm_ne (hT a ha).limit (hT a ha).invol
  obtain ⟨A, hA, W, hW, hsub, h⟩ := projective_near B hv hU (fun a ha _ => (he a ha).1)
    (by
      intro a b c ha hb hc _ _ _ hd
      have hh : polar Q (castV K b) (castV K a) ≠ 0 := by
        rw [cast_pair, Rat.cast_ne_zero]
        exact hpair b a hb ha
      exact (hT a ha).incidence (hT b hb) (hT c hc) hq hh (hr a b c ha hb hc hd))
    (by
      intro a b ha hb hna hnb ht
      filter_upwards [hp a b ha hb hna hnb ht,(he a ha).2,(he b hb).2] with i hi hu hv
      obtain ⟨z, _, hz⟩ := parallel_of_turn_eq Q _ _ hu.1 (hu.2.symm.trans (hi.trans hv.2))
      exact ⟨z, hz⟩)
  refine ⟨A, hA, W, hW, hsub, fun a ha => ?_⟩
  filter_upwards [h a ha,(he a (hsub ha)).2] with i hi hu
  obtain ⟨t, ht, heq⟩ := hi
  change polar Q (B a i) (B a i) ≠ 0 ∧ T a i = turn Q (B a i) at hu
  rw [heq, turn_parallel _ _ _ ht] at hu
  exact ⟨fun hh => hu.1 (by simp [map_smul, LinearMap.smul_apply, hh]), hu.2⟩

end
end ZilberPink.HalfTurns
