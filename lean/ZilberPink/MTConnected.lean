import ZilberPink.AffineConnected
import ZilberPink.PointGroupWords

/-!
# Classical connectedness of the complex Mumford–Tate group

An algebraic matrix group with prime vanishing ideal is the
principal open given by the determinant in its irreducible
affine closure.
-/

namespace ZilberPink.Coordinates

open Set MatrixWords

variable {r : ℕ} {G : Set (Mat r)}

theorem RationalGroup.mem_of_affine (hG : RationalGroup G) {A : Mat r}
    (h : A ∈ affine G) (hd : A.det ≠ 0) : A ∈ G := by
  obtain ⟨E, he⟩ := hG.equations
  rw [he]
  refine ⟨hd, fun p hp => ?_⟩
  rw [MvPolynomial.eval₂_eq_eval_map]
  apply h
  intro B hB
  rw [he] at hB
  simpa only [eval, MvPolynomial.eval₂_eq_eval_map] using hB.2 p hp

theorem RationalGroup.isPreconnected_of_prime (hG : RationalGroup G) (hp : (vanishing G).IsPrime) :
    IsPreconnected G := by
  let n := Fintype.card (Fin r × Fin r)
  let e := Fintype.equivFin (Fin r × Fin r)
  let f : Vec n → Mat r := fun v i j => v (e (i, j))
  let g : Mat r → Vec n := fun A i => A (e.symm i).1 (e.symm i).2
  have hfg (A : Mat r) : f (g A) = A := by ext i j; simp [f, g]
  have hf : Continuous f := continuous_pi fun i => continuous_pi fun j => continuous_apply (e (i, j))
  let P := PrimeSpectrum.comap (MvPolynomial.rename e.symm).toRingHom ⟨vanishing G, hp⟩
  let D : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) ℂ) := fun i j => MvPolynomial.X (e (i, j))
  have hd (v : Vec n) : MvPolynomial.eval v D.det = (f v).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact MvPolynomial.eval_X _
  have hgo (A : Mat r) (hA : A ∈ G) : g A ∈ PrimeChart.locus P := by
    intro p h
    have hm := (mem_vanishing (MvPolynomial.rename e.symm p)).mp h A hA
    rw [eval, MvPolynomial.eval_rename] at hm
    exact hm
  have hback (v : Vec n) (hv : v ∈ PrimeChart.locus P) : f v ∈ affine G := by
    intro p h
    have hm : MvPolynomial.rename e p ∈ P.asIdeal := by
      change MvPolynomial.rename e.symm (MvPolynomial.rename e p) ∈ vanishing G
      rw [MvPolynomial.rename_rename, e.symm_comp_self, MvPolynomial.rename_id_apply]
      exact (mem_vanishing p).mpr h
    have he := hv _ hm
    rw [MvPolynomial.eval_rename] at he
    exact he
  have he : f '' {v | v ∈ PrimeChart.locus P ∧ MvPolynomial.eval v D.det ≠ 0} = G := by
    apply Subset.antisymm
    · rintro _ ⟨v, ⟨hv, h⟩, rfl⟩
      exact hG.mem_of_affine (hback v hv) (hd v ▸ h)
    intro A hA
    refine ⟨g A, ⟨hgo A hA, ?_⟩, hfg A⟩
    rw [hd, hfg]
    exact hG.det_ne hA
  rw [← he]
  exact (PrimeChart.isPreconnected_locus_ne P D.det).image f hf.continuousOn

theorem isConnected_pointGroup (w : ℤ) (a : Fin r → ℤ) {B : Mat r} (hB : B.det ≠ 0) :
    IsConnected (pointGroup w a B) :=
  ⟨⟨1, (rational_pointGroup w a B hB).one_mem⟩,
    (rational_pointGroup w a B hB).isPreconnected_of_prime (prime_pointGroup w a hB)⟩

end ZilberPink.Coordinates
