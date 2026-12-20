import ZilberPink.MotionSitesSplit
import ZilberPink.MotionSitesOmissions
import ZilberPink.MotionRealizationFinite

/-!
# A single ordinary mark and finitely many moving characters per rank
-/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation Infinitesimal LogDegree AffineLine PathCover Energy.Characters ConjugateReturn
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {x y z : punctured P}
    {e : Change ⟨P,x⟩ ⟨P,y⟩} {f : Change ⟨P,y⟩ ⟨P,z⟩}

open Equations.Filtered
variable {r : ℕ} {V : Variation (model P) r}

private theorem ordinary_nat (P : Finset ℂ) : ∃ n : ℕ, n ≤ P.card ∧ (n:ℂ) ∉ P := by
  classical
  by_contra! h
  have he : (Finset.range (P.card+1)).image (fun n : ℕ => (n:ℂ)) ⊆ P := by
    intro a ha
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ha
    exact h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  have ht := Finset.card_le_card he
  rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range] at ht
  omega

def defaultMark (P : Finset ℂ) : punctured P :=
  ⟨(ordinary_nat P).choose,(ordinary_nat P).choose_spec.2⟩

theorem defaultMark_spec (P : Finset ℂ) : ∃ n : ℕ, n ≤ P.card ∧ (defaultMark P).val = n :=
  ⟨_,(ordinary_nat P).choose_spec.1,rfl⟩

theorem defaultMark_algebraic (P : Finset ℂ) : IsAlgebraic ℚ (defaultMark P).val := by
  obtain ⟨n,_,hn⟩ := defaultMark_spec P
  exact hn.symm ▸ mem_algebraicClosure_iff.mp (natCast_mem (algebraicClosure ℚ ℂ) n)

/-- Systems of weight zero having full monodromy Lie algebra and the
same ordinary character as their own moving adjoint. -/
def adjointSystems (P : Finset ℂ) (x : punctured P) (r : ℕ) : Set (Variation (model P) r) :=
  {W | W.weight = 0 ∧ W.FullMonodromyLie (smooth P) (ClosedFamily.mark x) ∧
    ∃ D : W.MonodromySplit (smooth P) (ClosedFamily.mark x), W.EqualLoopTraces D.moving.variation}

theorem moving_mem (D : V.MonodromySplit (smooth P) (ClosedFamily.mark x)) :
    D.moving.variation ∈ adjointSystems P x D.s := by
  obtain ⟨E⟩ := D.moving.variation.exists_monodromySplit_smooth (smooth P) (ClosedFamily.mark x)
  have h := D.loopInclusion_bracket (A:=ClosedFamily.plane P) E
  have he : E.s = D.s := E.rank_eq.trans (D.moving_rank_at (A:=ClosedFamily.plane P) _)
  exact ⟨D.moving.weighted.weight,D.fullLie,E,fun z γ => (h.equalLoopTraces_of_rank he z γ).symm⟩

def adjointList (P : Finset ℂ) (r : ℕ) : Finset (Variation (model P) r) :=
  (finite_omission_test (adjointSystems P (defaultMark P) r)).choose

theorem adjointList_subset (P : Finset ℂ) (r : ℕ) :
    (adjointList P r : Set _) ⊆ adjointSystems P (defaultMark P) r :=
  (finite_omission_test _).choose_spec.1

/-- The number of systems is finite for each fixed rank and puncture set.
The traces still range over all allowed motions and conjugates. -/
def OmissionTest (P : Finset ℂ) : Prop :=
  ∀ r, ∀ W ∈ adjointList P r, ∃ S, DetectsTraces (defaultMark P) r S ∧
    ∀ γ ∈ S, ¬ FillsDisk (readings W (defaultMark P) γ).1 (readings W (defaultMark P) γ).2

theorem omissionTest_iff_adjoints (P : Finset ℂ) : OmissionTest P ↔
    ∀ r, ∀ W ∈ adjointSystems P (defaultMark P) r, OmitsDisks W (defaultMark P) :=
  forall_congr' (fun r => ((finite_omission_test (adjointSystems P (defaultMark P) r)).choose_spec.2 _).symm)

end
end ZilberPink.ScottMotion
