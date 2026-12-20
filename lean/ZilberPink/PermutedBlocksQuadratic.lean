import ZilberPink.PermutedBlocksScale
import ZilberPink.PermutedBlocksTransition

/-!
# The rational endomorphism in the nonsplit rank-six case
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

theorem exists_atom (hs : 0 < D.s) : ∃ K : LieIdeal ℂ (D.movingLie ℂ), IsAtom K := by
  letI := D.isSemisimple_movingLie ℂ
  rcases eq_bot_or_exists_atom_le (⊤ : LieIdeal ℂ (D.movingLie ℂ)) with h|⟨K,h,_⟩
  · have he : (⊤ : Submodule ℂ (D.movingLie ℂ)) = ⊥ := congrArg LieSubmodule.toSubmodule h
    have hd := congrArg (fun U : Submodule ℂ (D.movingLie ℂ) => finrank ℂ U) he
    dsimp only at hd
    rw [finrank_top,finrank_bot,←(D.movingLieEquiv ℂ).finrank_eq,finrank_pi,Fintype.card_fin] at hd
    omega
  exact ⟨K,h⟩

theorem split_or_scale (hs : D.s = 6) :
    (∃ K, IsAtom K ∧ Defined (D.idealCoordinates K)) ∨
    (∃ K A, IsAtom K ∧ Signs D K A ∧ Nonempty (Scale A)) := by
  obtain ⟨K,hK⟩ := exists_atom D (by omega)
  by_cases hr : Defined (D.idealCoordinates K)
  · exact .inl ⟨K,hK,hr⟩
  obtain ⟨A,hA⟩ := exists_signs D K
  exact .inr ⟨K,A,hK,hA,hA.scale hs hK hr⟩

variable {D J} {A : Mat D.s}

theorem Signs.bracket_change (h : Signs D J A) (hs : D.s = 6) (hj : IsAtom J)
    (R : RationalChange D.s) (ht : R.l ∈ D.E.bracketGroup) :
    Commute A R.l ∨ A * R.l = -(R.l * A) := by
  rcases FrickeIdeal.atom_dichotomy D J hj ht with hu|hu
  · exact .inl (h.commute_of hu (exchange D J J ht rfl hu))
  right
  have hd := (atom_three D J (by omega) hj).trans (compl_dim D J hs hj).symm
  have hv := exchange D J J.killingCompl ht hd hu
  rw [double_compl D J hs hj] at hv
  apply ext_ideal D J
  · intro u hu'
    rw [neg_mulVec,←mulVec_mulVec,←mulVec_mulVec,h.1 _ hu',h.2 _ (hu hu')]
  intro v hv'
  rw [neg_mulVec,←mulVec_mulVec,←mulVec_mulVec,h.2 _ hv',h.1 _ (hv hv'),mulVec_neg,neg_neg]

variable (D) in
/-- The rational endomorphism can change sign under monodromy. -/
structure Multiplier where
  B : Mat D.s
  rational : ∀ i j, ∃ q : ℚ, (q : ℂ) = B i j
  d : ℚ
  positive : 0 < d
  nonsquare : ∀ q : ℚ, q^2 ≠ d
  sq : B * B = (d:ℂ) • 1
  centroid : ∀ u, Commute B (D.E.adjointMap ℂ u)
  hodge : ∀ i x, x ∈ D.moving.variation.patch i → ∀ t ≠ 0,
    Commute B (torusOperator 0 D.moving.label (D.moving.H i x) t)
  sign : ∀ R : RationalChange D.s, R.l ∈ D.E.bracketGroup →
    Commute B R.l ∨ B * R.l = -(R.l * B)

theorem Signs.multiplier (h : Signs D J A) (hs : D.s = 6) (hj : IsAtom J) (s : Scale A) :
    Nonempty (Multiplier D) := by
  let B := s.c • A
  have he {T : Mat D.s} (ht : Commute A T) : Commute B T := by
    change B*T=T*B
    rw [show B = s.c • A from rfl,smul_mul_assoc,mul_smul_comm,ht.eq]
  refine ⟨⟨B,fun i j => rational_of_fixed (fun σ => congrFun (congrFun (s.fixed σ) i) j),
    s.d,s.positive,s.nonsquare,?_,fun u => he (h.commute_bracket u),
    fun _ _ hi _ ht => he (h.commute_torus hj hi ht),fun R ht => ?_⟩⟩
  · change (s.c • A) * (s.c • A) = _
    rw [smul_mul_assoc,mul_smul_comm,h.sq,smul_smul,←pow_two,s.sq]
  rcases h.bracket_change hs hj R ht with hr|hr
  · exact .inl (he hr)
  right
  rw [show B = s.c • A from rfl,smul_mul_assoc,mul_smul_comm,hr,smul_neg]

variable (D) in
theorem split_or_multiplier (hs : D.s = 6) :
    (∃ K, IsAtom K ∧ Defined (D.idealCoordinates K)) ∨ Nonempty (Multiplier D) := by
  rcases split_or_scale D hs with h|⟨J,A,hJ,hA,⟨s⟩⟩
  · exact .inl h
  exact .inr (hA.multiplier hs hJ s)

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
