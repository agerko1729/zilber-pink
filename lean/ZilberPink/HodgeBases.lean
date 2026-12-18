import ZilberPink.CommonScalar
import ZilberPink.DetectorStack
import ZilberPink.HomogeneousTensors

/-!
# Small bases and small line detectors

In each padded tensor representation separate total Hodge weights.
The integral balanced tensors of a single total weight are common
eigenvectors of the whole point group, by rational minimality.
Stack a small spanning family to replace a possibly large detector.
-/

namespace ZilberPink.Coordinates.Tensor

open Set

variable {r m k n : ℕ} {w p : ℤ} {a : Fin r → ℤ} {B : Mat r}
    {Q : Matrix (Fin r) (Fin r) ℚ}

/-- Integral tensors of a single total weight and circle weight zero. -/
def hodgeVectors (w : ℤ) (a : Fin r → ℤ) (B : Mat r) (m k : ℕ) (p : ℤ) :
    Set (Word r m k → ℂ) :=
  {v | IntegralVec v ∧ Balanced w a B v ∧ HomogeneousWeight w p v}

/-- The integral vectors need only span over the field. No basis of
the saturated lattice is required. -/
def BasisBound (S : Set (Word r m k → ℂ)) (H : ℕ) : Prop :=
  ∃ n, ∃ b : Fin n → Word r m k → ℂ,
    LinearIndependent ℂ b ∧ (∀ j, b j ∈ S) ∧ (∀ j s, ‖b j s‖ ≤ H) ∧
      S ⊆ Submodule.span ℂ (range b)

theorem BasisBound.mono {S : Set (Word r m k → ℂ)} {H K : ℕ}
    (h : BasisBound S H) (hH : H ≤ K) : BasisBound S K := by
  obtain ⟨n, b, hi, hb, hh, he⟩ := h
  exact ⟨n, b, hi, hb, fun j s => (hh j s).trans (Nat.cast_le.mpr hH), he⟩

theorem exists_basisBound (S : Set (Word r m k → ℂ)) : ∃ H : ℕ, BasisBound S H := by
  classical
  obtain ⟨t, ht, he, hi⟩ := exists_linearIndependent ℂ S
  letI := hi.finite
  letI := Fintype.ofFinite t
  let e := (Fintype.equivFin t).symm
  let b := fun i => (e i).val
  have hr : range b = t := by
    ext v
    exact ⟨fun ⟨i, h⟩ => h ▸ (e i).property, fun hv => ⟨e.symm ⟨v, hv⟩, by simp [b]⟩⟩
  choose K hK using fun j s => exists_nat_ge ‖b j s‖
  let H := Finset.univ.sup (fun j => Finset.univ.sup (K j))
  refine ⟨H, _, b, hi.comp e e.injective, fun j => ht (e j).property, fun j s => ?_, ?_⟩
  · have hb : K j s ≤ H := (Finset.le_sup (f := K j) (Finset.mem_univ s)).trans
      (Finset.le_sup (f := fun i => Finset.univ.sup (K i)) (Finset.mem_univ j))
    exact (hK j s).trans (Nat.cast_le.mpr hb)
  · rw [hr, he]
    exact Submodule.subset_span

theorem common_scalar_of_hodgeVectors (hB : B.det ≠ 0)
    {b : Fin n → Word r m k → ℂ} (hb : ∀ j, b j ∈ hodgeVectors w a B m k p) :
    ∀ T ∈ pointGroup w a B, ∃ c : ℂ, c ≠ 0 ∧ ∀ j, (rho m k T).mulVec (b j) = c • b j := by
  have hG := rational_common_scalar b (fun j => (hb j).1)
  intro T ht
  refine (pointGroup_le w a B hG ?_ ht).2
  rintro S ⟨z, hz, h⟩
  have hi := torus_invertible w a B hB (show S ∈ hodgeTorus w a B from ⟨z, hz, h⟩)
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  refine ⟨hi, (‖z‖ : ℂ) ^ p, zpow_ne_zero _ hn, fun j => ?_⟩
  rw [(torusOperator_iff w a B hB z S).mpr h]
  exact (hb j).2.1.torus_eigen hB (hb j).2.2 hz

/-- Small vectors spanning the relevant Hodge space suffice.
Their size need not bound the entries of the original detector. -/
theorem LineDetector.exists_small_of_basisBound (D : LineDetector (pointGroup w a B))
    (hB : Polarized w a Q B) {H : ℕ}
    (h : ∀ p, BasisBound (hodgeVectors w a B D.m D.k p) H) :
    ∃ d : LineDetector (pointGroup w a B), d.m = D.m ∧ d.k = D.k + (D.k + D.k) ∧
      ∀ i, ‖d.v i‖ ≤ H := by
  have hT := torus_le_pointGroup w a B
  obtain ⟨p, hp⟩ := D.exists_homogeneousWeight hB.basis hT
  obtain ⟨n, b, hi, hb, hh, he⟩ := h p
  have hn : n ≤ Fintype.card (Word r D.m D.k) := by
    simpa only [Fintype.card_fin, Module.finrank_pi] using hi.fintype_card_le_finrank
  exact D.exists_stack hn b (fun j => (hb j).1) hh
    (he ⟨D.integral, D.balanced_of_torus hB hT, hp⟩) (common_scalar_of_hodgeVectors hB.basis hb)

end ZilberPink.Coordinates.Tensor
