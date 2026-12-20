import ZilberPink.ARSurjective

/-!
# Lifting through a possibly disconnected source group

If the target has prime vanishing ideal, take a source subset
with dense image and maximal vanishing ideal among all such
subsets. Its vanishing ideal is prime, so its graph admits a
generic section.
-/

namespace ZilberPink.Coordinates.RegularHom

open Set Filter MatrixWords
open scoped Topology Matrix.Norms.Elementwise

variable {r s : ℕ} {G : Set (Mat r)} {H : Set (Mat s)} {F : Mat r → Mat s}

private theorem exists_prime_subset (hp : (vanishing H).IsPrime) (hd : H ⊆ affine (F '' G)) :
    ∃ S ⊆ G, (vanishing S).IsPrime ∧ H ⊆ affine (F '' S) := by
  obtain ⟨I, ⟨S, hS, hs, rfl⟩, hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun I => ∃ S ⊆ G, H ⊆ affine (F '' S) ∧ vanishing S = I)
    ⟨vanishing G, G, Subset.rfl, hd, rfl⟩
  let cut := fun p : Pol r => {A ∈ S | eval A p = 0}
  have hcut (p : Pol r) (hn : p ∉ vanishing S) :
      ∃ P ∈ vanishing (F '' cut p), P ∉ vanishing H := by
    by_contra! hh
    have hc : cut p ⊆ S := fun _ ha => ha.1
    have he : vanishing (cut p) ≤ vanishing S :=
      hmax ⟨cut p, hc.trans hS, vanishing_le_iff.mp hh, rfl⟩
        (vanishing_le_iff.mpr (hc.trans (subset_affine S)))
    exact hn (he ((mem_vanishing p).mpr fun _ ha => ha.2))
  refine ⟨S, hS, ?_, hs⟩
  constructor
  · intro he
    have h₁ : 1 ∈ vanishing S := by rw [he]; trivial
    apply hp.ne_top
    apply (Ideal.eq_top_iff_one _).mpr
    apply vanishing_le_iff.mpr hs
    apply (mem_vanishing _).mpr
    rintro _ ⟨A, hA, rfl⟩
    exact (map_one _).trans ((map_one _).symm.trans ((mem_vanishing _).mp h₁ A hA))
  intro p q hpq
  by_contra! hn
  obtain ⟨P, hP, hP'⟩ := hcut p hn.1
  obtain ⟨Q, hQ, hQ'⟩ := hcut q hn.2
  have hPQ : P * Q ∈ vanishing (F '' S) := by
    apply (mem_vanishing _).mpr
    rintro _ ⟨A, hA, rfl⟩
    have hh := (mem_vanishing _).mp hpq A hA
    rw [map_mul, mul_eq_zero] at hh ⊢
    exact hh.imp (fun hu => (mem_vanishing _).mp hP _ ⟨A, ⟨hA, hu⟩, rfl⟩)
      (fun hu => (mem_vanishing _).mp hQ _ ⟨A, ⟨hA, hu⟩, rfl⟩)
  exact (hp.mem_or_mem (vanishing_le_iff.mpr hs hPQ)).elim hP' hQ'

theorem exists_dominant_prime_subset (hp : (vanishing H).IsPrime) (hd : H ⊆ affine (F '' G)) :
    ∃ S ⊆ G, (vanishing S).IsPrime ∧ H ⊆ affine (F '' S) :=
  exists_prime_subset hp hd

theorem exists_local_lift_of_prime_target (h : RegularHom G F) (hG : RationalGroup G)
    (hH : RationalGroup H) (hp : (vanishing H).IsPrime)
    (hm : MapsTo F G H) (hd : H ⊆ affine (F '' G)) :
    ∃ L : Mat s → Mat r, AnalyticAt ℂ L 1 ∧ L 1 = 1 ∧
      ∀ᶠ B in 𝓝 1, B ∈ H → L B ∈ G ∧ F (L B) = B := by
  obtain ⟨S, hS, hs, hi⟩ := exists_prime_subset hp hd
  exact h.exists_local_lift_of_subset hG hS hs hH hm hi

theorem map_lieSpace_of_prime_target (h : RegularHom G F) (hG : RationalGroup G)
    (hH : RationalGroup H) (hp : (vanishing H).IsPrime)
    (hm : MapsTo F G H) (hd : H ⊆ affine (F '' G)) :
    (lieSpace hG).map (fderiv ℂ F 1).toLinearMap = lieSpace hH := by
  obtain ⟨_, hL, h₀, he⟩ := h.exists_local_lift_of_prime_target hG hH hp hm hd
  exact SetLike.coe_injective (Subset.antisymm (image_subset_iff.mpr (h.maps_lie_of_mapsTo hm))
    (h.surjOn_lie_of_local_lift hL h₀ he))

theorem map_lieSpace_of_frameClosure (h : RegularHom G F) (hG : RationalGroup G)
    {w : ℤ} {b : Fin s → ℤ} {C : Mat s} (hC : C.det ≠ 0)
    (he : frameClosure (F '' G) = pointGroup w b C) :
    (lieSpace hG).map (fderiv ℂ F 1).toLinearMap = lieSpace (rational_pointGroup w b C hC) := by
  apply h.map_lieSpace_of_prime_target hG (rational_pointGroup w b C hC) (prime_pointGroup w b hC)
  · intro A hA
    rw [← he]
    exact ⟨h.det_ne hG hA, subset_affine _ ⟨A, hA, rfl⟩⟩
  rw [← he]
  exact fun _ hA => hA.2

end ZilberPink.Coordinates.RegularHom
