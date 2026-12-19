import ZilberPink.NPFiber

/-!
# Coordinates and local injectivity of a finite projection

On a principal open, each lifted point is isolated in
all nearby fibers by one fixed coordinate neighborhood.
The projection itself is given by polynomial coordinates.
-/

namespace ZilberPink.PrimeChart

open Set Filter Coordinates
open scoped Topology

variable {n d : ℕ} (P : Spec n) [Algebra (Pol d) (Coord P)]

theorem exists_projection_equation (q : Pol d) :
    ∃ p : Pol n, ∀ t : Vec d, ∀ x ∈ projectionFiber P t, MvPolynomial.eval x p = MvPolynomial.eval t q := by
  obtain ⟨p,hp⟩ := Ideal.Quotient.mkₐ_surjective ℂ P.asIdeal (algebraMap (Pol d) (Coord P) q)
  change coordMap P p = _ at hp
  refine ⟨p,?_⟩
  rintro t _ ⟨g,hg,rfl⟩
  rw [eval_coordMap,hp,hg]

variable [IsScalarTower ℂ (Pol d) (Coord P)]

theorem exists_projection_coordinates : ∃ f : Vec n → Vec d, Continuous f ∧
    ∀ (t : Vec d) (x : Vec n), x ∈ projectionFiber P t ↔ x ∈ locus P ∧ f x = t := by
  choose p hp using fun i : Fin d => exists_projection_equation P (MvPolynomial.X i)
  let f := fun (x : Vec n) i => MvPolynomial.eval x (p i)
  have he {t : Vec d} {x : Vec n} (h : x ∈ projectionFiber P t) : f x = t :=
    funext fun i => (hp i t x h).trans (MvPolynomial.eval_X i)
  refine ⟨f,continuous_pi fun i => (p i).continuous_eval,fun t x => ⟨fun h => ⟨?_,he h⟩,?_⟩⟩
  · obtain ⟨g,_,rfl⟩ := h
    exact mem_locus_coords P g
  rintro ⟨hx,hh⟩
  obtain ⟨g,hg⟩ := exists_character P hx
  obtain ⟨v,hv⟩ := exists_above (d := d) g
  have h : x ∈ projectionFiber P v := ⟨g,hv,hg⟩
  rwa [← he h,hh] at h

variable [Algebra.IsIntegral (Pol d) (Coord P)] [FaithfulSMul (Pol d) (Coord P)]

theorem exists_projection_injective_test :
    ∃ q : Pol d, q ≠ 0 ∧ ∀ t : Vec d, MvPolynomial.eval t q ≠ 0 → ∀ x ∈ projectionFiber P t,
      ∃ U ∈ 𝓝 x, ∀ᶠ v in 𝓝 t, (projectionFiber P v ∩ U).Subsingleton := by
  choose r hr hs using fun i => exists_simple_test (d := d) (coords P i)
  refine ⟨∏ i, r i,Finset.prod_ne_zero_iff.mpr fun i _ => hr i,?_⟩
  rintro t ht _ ⟨g,hg,rfl⟩
  simp only [map_prod,Finset.prod_ne_zero_iff,Finset.mem_univ,forall_const] at ht
  obtain ⟨a,_,_,U,hU,hl⟩ := exists_analytic_tuple (fun i => hg.root (coords P i))
    (fun i => hs i t _ (ht i) (hg.root _))
  refine ⟨U,hU,?_⟩
  filter_upwards [hl] with v hv
  have he (x : Vec n) (hx : x ∈ projectionFiber P v ∩ U) : x = a v := by
    obtain ⟨⟨k,hk,rfl⟩,h⟩ := hx
    exact (hv _ h).mp (fun i => hk.root _)
  exact fun _ hx _ hy => (he _ hx).trans (he _ hy).symm

end ZilberPink.PrimeChart
