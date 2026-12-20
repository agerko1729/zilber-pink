import ZilberPink.PeriodSectionJetsMarking

/-!
# From algebraic section jets to an arithmetic model

The node coordinates make the filtration standard and
the bracket algebraic. The only simultaneous test among
the distinct nodes is algebraicity of the space of jets.
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates PlaneFlag
noncomputable section

variable {r : ℕ} {P S : Finset ℂ} {c a : Fin r → ℤ} {A B : ℂ → Mat r} {U V C : Data r}
    {M : Numerators r} {b d m : ℕ} (D : Frame P A U b)

def Frame.Algebraic (S : Finset ℂ) (c a : Fin r → ℤ) : Prop :=
  ∃ C T W, Marking S c U C T W ∧ AlgebraicBracket S C ∧ AlgebraicSpace (space S a A (D.mark T))

theorem Frame.atNodes (E : Frame P B V b) (hs : ∀ z ∈ S, z ∉ P)
    (hd : ∀ i j, a i - a j ≤ d) {T W K L : ℂ → Mat r}
    (h : Marking S c U C T K) (k : Marking S c V C W L)
    (he : space S a A (D.mark T) = space S a B (E.mark W)) :
    AtNodes c U V (d+(r+1)*b) S := by
  obtain ⟨Q,hQ,hq⟩ := D.compare E hs hd (fun z hz => det_ne_zero_of_right_inverse (k z hz).right) he.le
  obtain ⟨R,hR,hr⟩ := E.compare D hs hd (fun z hz => det_ne_zero_of_right_inverse (h z hz).right) he.ge
  exact ⟨Q,R,hQ,hR,fun z hz => ⟨(hq z hz).1,(hr z hz).1,agreement_compare (h z hz) (k z hz)
    (hq z hz).2 (hr z hz).2⟩⟩

theorem Frame.arithmetic_of_algebraic (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hs : ∀ t ∈ S, IsAlgebraic ℚ t) (ho : ∀ t ∈ S, t ∉ P) (hh : ∀ i j, a i - a j ≤ d)
    (hm : Numerator P U M) (hM : BoundedBy M m) (hr : RationalInParameter P U)
    (hn : P.card + m + 2*(d+(r+1)*b) < S.card) (h : D.Algebraic S c a) :
    ArithmeticModel P c U := by
  obtain ⟨C,T,W,hk,hc,he⟩ := h
  apply (arithmeticModel_iff_invariant hp hr).mpr
  intro σ
  have H : space S a A (D.mark T) =
      space S a (conjugate σ A) ((D.acted hp σ).mark (conjugate σ T)) := by
    rw [D.mark_acted hp σ]
    exact (algebraic_iff_eq hs).mp he σ
  have ht := D.atNodes (D.acted hp σ) ho hh hk (hk.acted hs hc σ) H
  have hu := (poly_iff_nodes hm (hm.acted hp σ) hM (fun i => map_degree σ (hM i)) ho hn).mpr ht
  exact hu.iso hm (hm.acted hp σ)

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
