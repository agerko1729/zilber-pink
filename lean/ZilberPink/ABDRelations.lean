import ZilberPink.ABDScale

/-!
# Simultaneous ordinary specialization from one diagonal scale

The ordinary tuples and their relation ideals may vary. After
choosing the scale, every low representative with a gap has
an implicit germ specializing the corresponding ordinary tuple.
-/

namespace ZilberPink.Precision

open Coordinates Filter MvPolynomial Separation
open scoped Topology

variable {m : ℕ}

theorem exists_specialization_tests (x : Vec m) :
    ∃ E : Finset (JetRing m), (∀ p ∈ E, ∀ e, IsAlgebraic ℚ (p.coeff e)) ∧
      (∀ p ∈ E, eval x p = 0) ∧ ∀ y, (∀ p ∈ E, eval y p = 0) → Specialization.Specializes x y := by
  classical
  let I := RingHom.ker (Specialization.value x)
  obtain ⟨F,hF⟩ := IsNoetherian.noetherian I
  let f := MvPolynomial.map (σ := Fin m) (algebraMap (algebraicClosure ℚ ℂ) ℂ)
  refine ⟨F.image f,?_,?_,fun y hy => ?_⟩
  · intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    exact Chow.algebraic_map q
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact (eval_map _ _ _).trans (show q ∈ I from hF ▸ Submodule.subset_span hq)
  have he : I ≤ RingHom.ker (Specialization.value y) := by
    rw [← hF,Submodule.span_le]
    intro q hq
    exact (eval_map _ _ _).symm.trans (hy _ (Finset.mem_image.mpr ⟨q,hq,rfl⟩))
  exact he

theorem exists_specialization_scale {I : Ultrafilter ℕ} (hI : (I : Filter ℕ) ≤ atTop) (x : ℕ → Vec m)
    {U : ℕ → Set (Vec m)} (hU : ∀ a, U a ∈ 𝓝 (x a)) :
    ∃ u, Tendsto u (I : Filter ℕ) atTop ∧
      ∀ (g : ℝ), 0 ≤ g → (∀ i, Moderate I u g (fun a => x a i)) →
        ∀ z : ℕ → Vec m, (∀ i, Negligible I u g (fun a => x a i - z a i)) → Gap I u g z →
          ∀ N : Locus.MaximalSystem I u z,
            ∀ᶠ a in (I : Filter ℕ), z a ∈ U a ∧ ∀ᶠ t in 𝓝 0, Specialization.Specializes (x a) ((N.chart a).c t) := by
  choose E hE h₀ hsp using fun a => exists_specialization_tests (x a)
  obtain ⟨u,hu,hL,h⟩ := exists_scale_for_neighborhoods hI x hU E hE
  refine ⟨u,hu,fun g hg hx z hd hz N => ?_⟩
  have hh := hL.eventually_vanish_germ ⟨hg,hu⟩ hx hd hz (.of_forall h₀) (N.exactLocus hu)
  filter_upwards [h g hg z hd,hh] with a ha he
  exact ⟨ha,he.mono fun t ht => hsp a _ ht⟩

end ZilberPink.Precision
