import ZilberPink.IntegralTensorEquations
import ZilberPink.RealGroupOrbit

/-!
# Containment of the Hodge torus in a fixed rational group

In polarized filtration frames the containment condition is
closed. Once the group contains one reference Hodge torus, a
single integral line detector tests containment in every frame.
-/

namespace ZilberPink.Coordinates

open Set Tensor

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {G : Set (Mat r)} {A B C : Mat r}

/-- All polarized frames of the real orbit of the reference flag. -/
def genericDomain (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (G : Set (Mat r)) (B : Mat r) : Set (polarizedFrames w a Q) :=
  Subtype.val ⁻¹' orbitFrames a (realIdentityGroup G) B

/-- Polarized filtration frames whose Hodge torus is contained in the group. -/
def containmentLocus (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (G : Set (Mat r)) : Set (polarizedFrames w a Q) :=
  {C | ∃ H, Polarized w a Q H ∧ (∀ p, step a C.val p = step a H p) ∧ hodgeTorus w a H ⊆ G}

namespace Tensor.LineDetector

/-- The filtration condition on the integral detecting tensor in GL. -/
def filteredFrames (D : LineDetector G) (w : ℤ) (a : Fin r → ℤ) : Set (Mat r) :=
  {A | A.det ≠ 0 ∧ ∀ s, weight w a s < 0 → (rho D.m D.k A⁻¹).mulVec D.v s = 0}

theorem mem_filteredFrames_of_torus (D : LineDetector G)
    (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G)
    (hA : A.det ≠ 0) (he : ∀ p, step a A p = step a B p) :
    A ∈ D.filteredFrames w a :=
  ⟨hA, (weight_zero_iff_filtered hB D.integral.real hA he).mp (D.balanced_of_torus hB hT)⟩

theorem real_orbit_subset_filteredFrames (D : LineDetector G) (hG : RationalGroup G)
    (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G) :
    orbitFrames a (realIdentityGroup G) B ⊆ D.filteredFrames w a := by
  rintro A ⟨ha, S, hs, he⟩
  exact ⟨ha, D.filtered_on_orbitFrames hG hB hT ⟨ha, S, realIdentityGroup_subset hs, he⟩⟩

theorem torus_subset_of_filteredFrames (D : LineDetector G) (hG : RationalGroup G)
    (hB : B.det ≠ 0) (hT : hodgeTorus w a B ⊆ G)
    (hC : Polarized w a Q C) (he : ∀ p, step a A p = step a C p)
    (ha : A ∈ D.filteredFrames w a) : hodgeTorus w a C ⊆ G := by
  have hv := (weight_zero_iff_filtered hC D.integral.real ha.1 he).mpr ha.2
  apply torus_le_of_circle w a hB hC.basis hG hT
  intro t ht hs
  refine (D.detects _).mpr ⟨torus_invertible w a C hC.basis (torusOperator_mem w a C hC.basis ht),
    1, one_ne_zero, ?_⟩
  rw [one_smul]
  exact (circle_fixed_iff w a hC.basis D.v).mpr hv t ht hs

theorem containmentLocus_eq (D : LineDetector G) (hG : RationalGroup G)
    (hB : B.det ≠ 0) (hT : hodgeTorus w a B ⊆ G) :
    containmentLocus w a Q G = Subtype.val ⁻¹' D.filteredFrames w a := by
  ext A
  constructor
  · rintro ⟨C, hc, he, ht⟩
    exact D.mem_filteredFrames_of_torus hc ht A.property.1 he
  · intro ha
    obtain ⟨_, C, hc, he⟩ := A.property
    exact ⟨C, hc, he, D.torus_subset_of_filteredFrames hG hB hT hc he ha⟩

theorem isClosed_filteredFrames (D : LineDetector G) (w : ℤ) (a : Fin r → ℤ)
    {S : Set (Mat r)} (hS : ∀ A ∈ S, A.det ≠ 0) :
    IsClosed (Subtype.val ⁻¹' D.filteredFrames w a : Set S) := by
  obtain ⟨E, hE⟩ := integral_weight_equations D.integral w a 0
  let f := fun (p : MvPolynomial (Fin r × Fin r) ℤ) (A : S) =>
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun ij => A.val ij.1 ij.2) p
  have hc (p) : Continuous (f p) := by
    simp only [f, MvPolynomial.eval₂_eq_eval_map]
    have ht : Continuous (fun (A : Mat r) (ij : Fin r × Fin r) => A ij.1 ij.2) :=
      continuous_pi fun ij => (continuous_apply ij.2).comp (continuous_apply ij.1)
    exact (MvPolynomial.map (Int.castRingHom ℂ) p).continuous_eval.comp
      (ht.comp continuous_subtype_val)
  have he : (Subtype.val ⁻¹' D.filteredFrames w a : Set S) = ⋂ p ∈ E, {A | f p A = 0} := by
    ext A
    simp only [mem_preimage, filteredFrames, mem_setOf_eq, mem_iInter]
    exact (and_iff_right (hS A.val A.property)).trans (hE A.val (hS A.val A.property))
  rw [he]
  exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_eq (hc p) continuous_const

end Tensor.LineDetector

namespace RationalGroup

variable (hG : RationalGroup G)

include hG

theorem genericDomain_subset_containmentLocus (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G) :
    genericDomain w a Q G B ⊆ containmentLocus w a Q G := by
  obtain ⟨D⟩ := exists_lineDetector hG
  rw [D.containmentLocus_eq hG hB.basis hT]
  exact preimage_mono (D.real_orbit_subset_filteredFrames hG hB hT)

theorem isClosed_containmentLocus (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) :
    IsClosed (containmentLocus w a Q G) := by
  rcases (containmentLocus w a Q G).eq_empty_or_nonempty with he | ⟨_, B, hB, _, hT⟩
  · rw [he]
    exact isClosed_empty
  · obtain ⟨D⟩ := exists_lineDetector hG
    rw [D.containmentLocus_eq hG hB.basis hT]
    exact D.isClosed_filteredFrames w a (fun _ h => h.1)

end RationalGroup
end ZilberPink.Coordinates
