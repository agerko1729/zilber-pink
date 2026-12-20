import ZilberPink.SpinArithFrame

/-!
# The discrepancy of an arithmetic moving frame is an inner derivation
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

open scoped Matrix.Norms.Frobenius
open PlaneVariation Infinitesimal
variable {δ : ArithmeticDerivation} {i : Space P} {x : ℂ}

namespace ArithFrame

variable {D} (E : ArithFrame D)

private theorem rational_adjoint (δ : ArithmeticDerivation) (j : Fin D.s) :
    (D.E.adjointMap ℂ (Pi.single j 1)).map δ = 0 := by
  change (EndHodge.unpack ((D.E.structureMatrix.map (Int.castRingHom ℂ)).mulVec (Pi.single j 1))).map δ = 0
  rw [mulVec_single_one]
  ext k l
  exact δ.map_intCast _

theorem inner (δ : ArithmeticDerivation) (i : Space P) :
    ∀ᶠ t in 𝓝 (coord i), ∃! u, D.E.adjointMap ℂ u = E.raw δ i t := by
  let b := fun j => E.U (some j)
  have hr (j) : Regular P (b j) := E.regular (some j)
  have hp : ∀ᶠ t in 𝓝 (coord i), Preserves (D.E.adjointMap ℂ) b (E.C.C i) t :=
    (E.site i).mono fun t ht => preserves_bracket D E.bracket ht.1.1 ht.2.1
  filter_upwards [E.site i,hp.eventually_nhds,E.sample δ i] with t ht hk hs
  have hg := (linearized_near hr ht.1.1 hk hs).self_of_nhds
  have hz : Linearized (D.E.adjointMap ℂ) δ b t (E.C.C i t) 0 := by
    have hv (v) : operation (fun j => arithVel δ (b j)) t v = 0 := by
      change (∑ j, v j • arithVel δ (E.U (some j)) t) = 0
      simp only [E.vel δ _ ht.1.1,smul_zero,Finset.sum_const_zero]
    intro j
    have hc : (0:Mat D.s).col j = 0 := rfl
    simp only [rational_adjoint,hc,map_zero,hv,mul_zero,zero_mul,add_zero]
  have he : Derives (D.E.adjointMap ℂ) (E.raw δ i t) :=
    hg.derives hz hs.det (by simp only [transportJet,raw,zero_mul,zero_add,sub_zero]) hk.self_of_nhds
  refine D.existsUnique_inner _ fun u v => ?_
  simpa only [add_mulVec,←mulVec_mulVec,D.E.adjoint_mulVec] using congrArg (fun T : Mat D.s => T.mulVec v) (he u)

theorem traceless {L : Block D.s} (hl : Supported D J L) (δ : ArithmeticDerivation) (i : Space P) :
    ∀ᶠ t in 𝓝 (coord i), L.Traceless (E.raw δ i t) := by
  filter_upwards [E.inner δ i] with t ht
  obtain ⟨u,hu⟩ := ht.exists
  rw [←hu]
  exact Block.traceless_inner D L hl.image u

end ArithFrame

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
