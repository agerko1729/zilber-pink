import ZilberPink.MHComponents
import ZilberPink.CountableFrameClosures

/-!
# The complex identity component is algebraically open and closed

Refine the prime decomposition in MHComponents by retaining the
relative Zariski closedness of each connected piece in GL.
Any union of classical connected components is then algebraic.
-/

namespace ZilberPink.Coordinates.RationalGroup

open Set MatrixWords

variable {r : ℕ} {G : Set (Mat r)} (hG : RationalGroup G)
include hG

private theorem exists_closed_preconnected_cover :
    ∃ (I : Type) (_ : Finite I) (S : I → Set (Mat r)), G = ⋃ i, S i ∧
      ∀ i, IsPreconnected (S i) ∧ frameClosure (S i) ⊆ S i := by
  let n := Fintype.card (Fin r × Fin r)
  let e := Fintype.equivFin (Fin r × Fin r)
  let f : Vec n → Mat r := fun v i j => v (e (i, j))
  let g : Mat r → Vec n := fun A i => A (e.symm i).1 (e.symm i).2
  have hfg (A : Mat r) : f (g A) = A := by ext i j; simp [f, g]
  have hgf (v : Vec n) : g (f v) = v := by ext i; simp [f,g]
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
  have hc (J) : frameClosure (S J) ⊆ S J := by
    rintro A ⟨hA,h⟩
    refine ⟨g A,⟨?_,by rwa [hd,hfg]⟩,hfg A⟩
    intro p hp
    have he := h (MvPolynomial.rename e.symm p) (by
      rintro _ ⟨v,⟨hv,_⟩,rfl⟩
      rw [MvPolynomial.eval_rename]
      change MvPolynomial.eval (g (f v)) p = 0
      rw [hgf]
      exact hv p hp)
    rwa [MvPolynomial.eval_rename] at he
  refine ⟨_, (I.finite_minimalPrimes_of_isNoetherianRing _).to_subtype, S, ?_,
    fun J => ⟨(PrimeChart.isPreconnected_locus_ne (P J) D.det).image f hf.continuousOn,hc J⟩⟩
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

theorem frameClosure_of_component_union {U : Set (Mat r)} (hu : U ⊆ G)
    (hs : ∀ A ∈ U, connectedComponentIn G A ⊆ U) : frameClosure U = U := by
  obtain ⟨I,hI,S,he,hS⟩ := hG.exists_closed_preconnected_cover
  letI := hI
  let J := {i : I // S i ⊆ U}
  have hh : U = ⋃ j : J, S j.val := by
    refine Subset.antisymm ?_ (iUnion_subset fun j => j.property)
    intro A hA
    obtain ⟨i,hi⟩ := mem_iUnion.mp (he.subset (hu hA))
    have his : S i ⊆ G := (subset_iUnion S i).trans he.symm.subset
    have hiu := ((hS i).1.subset_connectedComponentIn hi his).trans (hs A hA)
    exact mem_iUnion_of_mem (⟨i,hiu⟩ : J) hi
  refine Subset.antisymm ?_ fun _ h => ⟨hG.det_ne (hu h),subset_affine _ h⟩
  intro A hA
  rw [hh,mem_frameClosure_iUnion_iff] at hA
  obtain ⟨i,hi⟩ := hA
  exact i.property ((hS i.val).2 hi)

theorem frameClosure_component (A : Mat r) :
    frameClosure (connectedComponentIn G A) = connectedComponentIn G A := by
  apply hG.frameClosure_of_component_union (connectedComponentIn_subset _ _)
  intro B hB
  rw [connectedComponentIn_eq hB]

theorem frameClosure_diff_component (A : Mat r) :
    frameClosure (G \ connectedComponentIn G A) = G \ connectedComponentIn G A := by
  apply hG.frameClosure_of_component_union diff_subset
  rintro B ⟨hB,hn⟩ C hC
  refine ⟨connectedComponentIn_subset _ _ hC,fun he => hn ?_⟩
  rw [connectedComponentIn_eq he,← connectedComponentIn_eq hC]
  exact mem_connectedComponentIn hB

end ZilberPink.Coordinates.RationalGroup
