import ZilberPink.SpinArithEigen

/-!
# Each rational ternary ideal is unramified at every transcendental parameter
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

variable {J} {L : Block D.s}

theorem exists_derivation (hn : ¬ IsAlgebraic ℚ (coord i)) : ∃ δ : ArithmeticDerivation, δ (coord i) ≠ 0 := by
  by_contra! h
  exact hn (ArithmeticDerivation.detects h)

include E in
theorem live (hJ : IsAtom J) (hL : Supported D J L) (hx : ¬ IsAlgebraic ℚ (coord i)) :
    ∃ v, L.Live D.moving.variation i v (coord i) := by
  have he := hL.image
  have hk := hL.kills
  have hQ := hL.form i
  obtain ⟨a,H,hf⟩ := exists_local_frame D J L hJ he hk i hQ
  obtain ⟨j,hj⟩ := block_has_positive D J L hJ he hf
  have hu (k : Fin 3) : a k ≤ a j := by
    by_cases h : k = j
    · rw [h]
    exact (others_nonpositive hf.self_of_nhds.2.1 hj h).trans hj.le
  have hb : ∀ᶠ t in 𝓝 (coord i), PuncturedLine.HorizontalAt 0 a L.Q H t := by
    filter_upwards [hf.eventually_nhds,(PathCover.isOpen_punctured P).eventually_mem (coord_notMem i)]
      with t ht ht'
    exact horizontal_at ht' ht
  obtain ⟨v,ha,hn,hs⟩ := exists_analytic_column hb j
  have hp : ∀ᶠ t in 𝓝 (coord i), v t ∈ piece a (H t) (a j) := hs.mono fun _ h => highest_piece hu h
  have hm : ∀ᶠ t in 𝓝[≠] (coord i), ∀ c : ℂ, deriv v t ≠ c • v t := by
    refine moving_ray ha hn fun hc => hn (block_fixed_step D J L hJ he hf ?_)
    filter_upwards [hp,hc] with t ht ht'
    obtain ⟨c,he⟩ := ht'
    rw [he]
    exact piece_le_step hj.le (FiniteMonodromy.columns_smul ht c)
  have hc : ∀ᶠ t in 𝓝 (coord i), L.atFrame D.moving.variation i a (H t) t ∧
      v t ≠ 0 ∧ v t ∈ piece a (H t) (a j) := by
    filter_upwards [hf,ha.continuousAt.eventually_ne hn,hp] with t h₁ h₂ h₃
    exact ⟨h₁.2,h₂,h₃⟩
  have hshape : a j = 1 ∧ Shape a := by
    obtain ⟨t,ht,hpol,hv,hstep,hpiece⟩ := (hm.and (hb.filter_mono nhdsWithin_le_nhds |>.and
      ((ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds).and
        ((hs.eventually_nhds.filter_mono nhdsWithin_le_nhds).and
        (hc.filter_mono nhdsWithin_le_nhds))))).exists
    exact shape_of_moving_column hj hpol hv hpiece.2.1 hstep ht
  rw [hshape.1] at hc
  have hh := hc.self_of_nhds
  refine ⟨v,a,H,⟨hh.1.1,hshape.2,ha,hn,hh.2.2,?_,?_⟩,hc⟩
  · obtain ⟨δ,hd⟩ := exists_derivation hx
    obtain ⟨b,hb'⟩ := E.tangent δ ha hn hshape.2 (hc.mono fun _ h => ⟨h.1,h.2.2⟩)
    intro c hh'
    apply E.not_eigen hJ hL hd (hc.mono fun _ h => h.1) hn hh.2.2 (b + δ (coord i) * c)
    rw [hh',smul_smul,←add_sub_assoc] at hb'
    rw [add_smul,←hb',sub_add_cancel]
  exact hc.mono fun _ h => h.1.1.orthogonal _ _ _ _ h.2.2 h.2.2 (by omega)

end ArithFrame

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
