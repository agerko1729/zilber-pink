import ZilberPink.ClosedFamilyDeck
import ZilberPink.ClosedFamilyLoops

/-! Realization by compactness on increasing closed subsets of a
limiting punctured line. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open PathCover AffineLine Arithmetic

variable {P : Finset ℂ} {x : punctured P} {B : Mat r} {ρ : (model P).Loops (mark x) →* Square ℤ r}

private def Window (P : Finset ℂ) := {K : Set ℂ // IsClosed K ∧ K ⊆ punctured P}

theorem realize_windows (hB : Polarized w a Q B)
    (hspan : torusOperator w a B Complex.I ∈ Submodule.span ℂ (Set.range (imageMatrix (A:=plane P) ρ)))
    (h : ∀ K : Set ℂ, IsClosed K → K ⊆ punctured P → ∃ s : Sample x w a Q, s.rep = ρ ∧ s.Fixes K) :
    ∃ V : Variation (model P) r, V.weight = w ∧ V.label = a ∧ V.Q (mark x) = Q ∧ V.integerPiMatrices (mark x) = ρ := by
  classical
  let W := Finset (Window P)
  let K := fun i : W => ⋃ k ∈ i, k.val
  have hh (i : W) : ∃ s : Sample x w a Q, s.rep = ρ ∧ s.Fixes (K i) :=
    h _ (i.finite_toSet.isClosed_biUnion fun k _ => k.property.1) (iUnion₂_subset fun k _ => k.property.2)
  choose s hs ht using hh
  let F := fun i => (s i).frame
  have hu : ∀ᶠ i in (atTop : Filter W), Equivariant (A:=plane P) Q ρ (F i) :=
    .of_forall fun i => hs i ▸ (s i).equivariant
  have hd (q : Surface x) : HasDisk coordinate atTop w a Q F q := by
    obtain ⟨U,b,ho,hx,hU,he,hb⟩ := exists_disk q
    refine ⟨U,b,ho,hx,he,?_⟩
    let k : Window P := ⟨closure U,isClosed_closure,hU⟩
    filter_upwards [eventually_ge_atTop ({k}:W)] with i hi
    have hf : (s i).Fixes U := fun z hz => ht i z
      (mem_iUnion₂.mpr ⟨k,hi (Finset.mem_singleton_self k),subset_closure hz⟩)
    exact (s i).horizontal ho (subset_closure.trans hU) hb hf
  apply (Variation.exists_deckFiltration_iff (A:=plane P) (mark x) ρ).mp
  exact exists_filtration (A:=plane P) continuous_coordinate (fun _ _ _ => coordinate_plot _ _) hd hu hB hspan

end
end ZilberPink.Coordinates.ClosedFamily
