import ZilberPink.ConjugateClosureReturn
import ZilberPink.ModularDescentRankTwo
import ZilberPink.MAOrbit

/-!
# Arithmeticity for finite monodromy in arbitrary rank and all systems of rank at most two
-/

namespace ZilberPink.Fuchsian

open Matrix Set Coordinates Infinitesimal AffineLine PathCover ConjugateReturn FilteredLine
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t)

theorem ConjugateReturn.closure_finite {z : Space P} (h : (V.monodromyGroup z : Set (RationalChange r)).Finite) :
    (V.algebraicMonodromy z).Finite := by
  let S := RationalChange.l '' (V.monodromyGroup z : Set (RationalChange r))
  have hf : S.Finite := h.image _
  have hd : ∀ X ∈ S, X.det ≠ 0 := by rintro _ ⟨e,_,rfl⟩;exact e.det_left_ne_zero
  have he := image_frameClosure_of_finite hd (F:=id) FrameRegular.entry (by rwa [image_id])
  rw [image_id,image_id] at he
  change (frameClosure S).Finite
  rwa [he]

include hp in
theorem ArithmeticConnection.of_period_zero (h : V.data.p (whole (Space P)) = 0) :
    ArithmeticConnection V := by
  obtain ⟨z⟩ := (inferInstance : Nonempty (Space P))
  obtain ⟨a,ha,hx⟩ := Specialization.algebraic_near (coord z) ((isOpen_punctured P).mem_nhds (coord_notMem z))
  let x : punctured P := ⟨a,ha⟩
  have hf := closure_finite (V.finite_monodromy_of_period_zero (smooth P) h (of a ha))
  obtain ⟨A,C,_,hl,_⟩ := V.exists_regular_realization
  obtain ⟨S,_,hs⟩ := exists_generating_loops P x
  apply (iff_countable_short hp C hl hs hx).mpr
  intro γ _
  apply (hf.countable.image Matrix.trace).mono
  rintro _ ⟨σ,rfl⟩
  exact ⟨_,return_mem_monodromy x C σ hp hl hx γ,return_trace (conjugate_analytic hp C hl σ) (initial_map_det x C σ) γ⟩

include hp in
theorem ArithmeticConnection.of_finite_monodromy {z : Space P} (h : (V.monodromyGroup z : Set (RationalChange r)).Finite) :
    ArithmeticConnection V :=
  .of_period_zero hp (V.period_eq_zero_of_finite_monodromy_smooth (smooth P) h)

include hp in
theorem ArithmeticConnection.of_rank_le_two (V : Variation (model P) r) (hr : r ≤ 2) : ArithmeticConnection V := by
  by_cases h : V.data.p (whole (Space P)) = 0
  · exact .of_period_zero hp h
  have hn : 0 < V.data.p (whole (Space P)) := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm h)
  obtain ⟨i,j,he⟩ := V.adjacent_of_positive_period hn
  have hij : i ≠ j := by rintro rfl;omega
  have hr' : r = 2 := by omega
  subst r
  exact arithmetic_rank_two_positive hp hn

include hp in
theorem FilteredLine.arithmetic_rank_le_two {z : Space P} (D : V.MonodromySplit (smooth P) z) (hr : r ≤ 2) :
    ∃ T, Presents D D.moving.variation.label T ∧ Defined P T :=
  (ArithmeticConnection.of_rank_le_two hp V hr).presentation hp D

end
end ZilberPink.Fuchsian
