import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import ZilberPink.MTConnected

/-!
# Finitely many connected pieces of a rational matrix group

Decompose the affine vanishing ideal into its minimal
primes and remove the determinant hypersurface from each
prime locus. No connectedness assumption is needed.
-/

namespace ZilberPink.Coordinates.RationalGroup

open Set MatrixWords Filter
open scoped Topology

variable {r : ℕ} {G : Set (Mat r)} (hG : RationalGroup G)
include hG

theorem exists_preconnected_cover :
    ∃ (I : Type) (_ : Finite I) (S : I → Set (Mat r)), G = ⋃ i, S i ∧ ∀ i, IsPreconnected (S i) := by
  let n := Fintype.card (Fin r × Fin r)
  let e := Fintype.equivFin (Fin r × Fin r)
  let f : Vec n → Mat r := fun v i j => v (e (i, j))
  let g : Mat r → Vec n := fun A i => A (e.symm i).1 (e.symm i).2
  have hfg (A : Mat r) : f (g A) = A := by ext i j; simp [f, g]
  have hf : Continuous f := continuous_pi fun i => continuous_pi fun j => continuous_apply (e (i, j))
  let D : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) ℂ) := fun i j => MvPolynomial.X (e (i, j))
  have hd (v : Vec n) : MvPolynomial.eval v D.det = (f v).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact MvPolynomial.eval_X _
  let I := ⨅ A ∈ G, RingHom.ker (MvPolynomial.eval (g A))
  have hI (p : MvPolynomial (Fin n) ℂ) : p ∈ I ↔ ∀ A ∈ G, MvPolynomial.eval (g A) p = 0 := by
    simp only [I, Ideal.mem_iInf, RingHom.mem_ker]
  let P (J : I.minimalPrimes) : PrimeChart.Spec n := ⟨J.val, J.property.1.1⟩
  let S := fun J => f '' {v | v ∈ PrimeChart.locus (P J) ∧ MvPolynomial.eval v D.det ≠ 0}
  refine ⟨_, (I.finite_minimalPrimes_of_isNoetherianRing _).to_subtype, S, ?_,
    fun J => (PrimeChart.isPreconnected_locus_ne (P J) D.det).image f hf.continuousOn⟩
  apply Subset.antisymm
  · intro A hA
    have hk : I ≤ RingHom.ker (MvPolynomial.eval (g A)) := fun _ hp => (hI _).mp hp A hA
    letI := RingHom.ker_isPrime (MvPolynomial.eval (g A))
    obtain ⟨J, hJ, hj⟩ := Ideal.exists_minimalPrimes_le hk
    exact mem_iUnion.mpr ⟨⟨J, hJ⟩, g A, ⟨fun _ hp => hj hp, by rw [hd, hfg]; exact hG.det_ne hA⟩, hfg A⟩
  apply iUnion_subset
  rintro J _ ⟨v, ⟨hv, h⟩, rfl⟩
  apply hG.mem_of_affine _ (hd v ▸ h)
  intro p hp
  have hi : MvPolynomial.rename e p ∈ I := (hI _).mpr fun A hA => by
    rw [MvPolynomial.eval_rename]
    change eval (f (g A)) p = 0
    rw [hfg]
    exact hp A hA
  have he := hv _ (J.property.1.2 hi)
  rw [MvPolynomial.eval_rename] at he
  exact he

theorem finite_image_of_locally_constant {Y : Type*} {F : Mat r → Y}
    (h : ∀ A ∈ G, ∀ᶠ B in 𝓝 A, B ∈ G → F B = F A) : (F '' G).Finite := by
  obtain ⟨I, hI, S, he, hc⟩ := hG.exists_preconnected_cover
  letI := hI
  rw [he, image_iUnion]
  apply finite_iUnion
  intro i
  have hs : S i ⊆ G := he.symm ▸ subset_iUnion S i
  letI : PreconnectedSpace (S i) := isPreconnected_iff_preconnectedSpace.mp (hc i)
  have hl : IsLocallyConstant (fun A : S i => F A.val) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun A => ?_
    filter_upwards [(continuous_subtype_val.tendsto A).eventually (h A.val (hs A.property))] with B hB
    exact hB (hs B.property)
  apply Set.Subsingleton.finite
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact hl.apply_eq_of_preconnectedSpace ⟨A, hA⟩ ⟨B, hB⟩

end ZilberPink.Coordinates.RationalGroup
