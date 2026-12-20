import ZilberPink.SectionRatiosCriterion
import ZilberPink.OrbitTestList

/-!
# A finite scalar test in any Plücker bases

The number of tensor powers is bounded in terms of
the node and rank format. No bound on the arithmetic
heights of the entries is required here.
-/

namespace ZilberPink.OrbitDescent

noncomputable section

variable {I J C : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype C]

def ShortPlucker (W : J → Submodule ℂ (C × I → ℂ)) (N : ℕ) : Prop :=
  ListRatios Finset.univ (fun j => pluckerLine (exists_column_basis (W j)).choose) N

private theorem exists_fixed_size (d : J → ℕ) :
    ∃ N, ∀ (B : ∀ j, Matrix (C × I) (Fin (d j)) ℂ) (_ : ∀ j, LinearIndependent ℂ (B j).col) (n : ℕ), N ≤ n →
      (ListRatios Finset.univ (fun j => pluckerLine (B j)) n ↔
        ConfigurationRatios (fun j => pluckerLine (B j))) := by
  classical
  obtain ⟨N,hN⟩ := exists_list_bound I (fun j => Fin (d j)) (fun j => Fin (d j) → C) Finset.univ
  refine ⟨N,fun B hB n hn => ?_⟩
  let U := fun j => pluckerLine (B j)
  have hu : ∀ j, U j ≠ 0 := fun j => (pluckerLine_ne_zero_iff _).mpr (hB j)
  rw [configurationRatios_iff_move _ hu]
  constructor
  · intro h σ
    obtain ⟨A,hA,he⟩ := (hN U).mp (fun m hm => h m (hm.trans hn)) σ
    exact ⟨A,hA,fun j => he j (Finset.mem_univ _)⟩
  intro h m _
  apply (boundedRatios_iff _).mpr
  apply (algebraicRatios_repeated_iff_move _).mpr _ m
  intro σ
  obtain ⟨A,hA,he⟩ := h σ
  let W := fun j : activeList Finset.univ U => U j.val
  change ∃ A : Matrix I I ℂ, A.det ≠ 0 ∧ LineMoves (joined W) (conjugate σ (joined W)) A
  rw [← show joined (fun j => conjugate σ (W j)) = conjugate σ (joined W) from joined_map W σ.toRingEquiv]
  exact ⟨A,hA,lineMoves_joined _ _ fun j => he j.val⟩

theorem exists_short_plucker (I J C : Type) [Fintype I] [DecidableEq I] [Fintype J] [Fintype C] :
    ∃ N, ∀ W : J → Submodule ℂ (C × I → ℂ), PluckerRatios W ↔ ShortPlucker W N := by
  classical
  let k := Fintype.card (C × I)
  choose n hn using fun d : J → Fin (k+1) => exists_fixed_size (I := I) (C := C) (fun j => (d j).val)
  refine ⟨Finset.univ.sup n,fun W => ?_⟩
  have hk (j : J) : Module.finrank ℂ (W j) < k+1 := by
    have h := Submodule.finrank_le (W j)
    rw [Module.finrank_pi] at h
    exact Nat.lt_succ_of_le h
  let d := fun j => (⟨_,hk j⟩ : Fin (k+1))
  have h := hn d
  have hd := Finset.le_sup (f := n) (Finset.mem_univ d)
  let B := fun j => (exists_column_basis (W j)).choose
  have hi := fun j => (exists_column_basis (W j)).choose_spec.1
  have he := fun j => (exists_column_basis (W j)).choose_spec.2
  exact (pluckerRatios_iff_basis W B hi he).trans (h B hi _ hd).symm

end
end ZilberPink.OrbitDescent

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Coordinates AffineLine PlaneVariation OrbitDescent
noncomputable section

def FiniteSampleRatios {P : Finset ℂ} {r : ℕ} (W : Variation (model P) r) (a : Fin r → ℤ) (N : ℕ) : Prop :=
  ShortPlucker (diagram (excluded W.label) (sampledSpace W (sample P r) a)) N

theorem exists_sample_bound (P : Finset ℂ) (r : ℕ) :
    ∃ N, ∀ (W : Variation (model P) r) (a : Fin r → ℤ),
      SampleRatios W (sample P r) a ↔ FiniteSampleRatios W a N := by
  let I := Fin r × ↥(sample P r)
  obtain ⟨N,hN⟩ := exists_short_plucker I (Option I) (Bool × Fin r)
  exact ⟨N,fun _ _ => hN _⟩

theorem arithmetic_iff_finiteSampleRatios {P : Finset ℂ} {r : ℕ}
    {V : Variation (model P) r} {z : Space P} (D : V.MonodromySplit (smooth P) z)
    (F : (D.moving.variation.planeAtlas (line_curve P)).Splitting) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) :
    (∃ U, Presents D D.moving.variation.label U ∧ Defined P U) ↔
      FiniteSampleRatios D.moving.variation F.degree (exists_sample_bound P D.s).choose :=
  (arithmetic_iff_sampleRatios D F hp).trans ((exists_sample_bound P D.s).choose_spec _ _)

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
