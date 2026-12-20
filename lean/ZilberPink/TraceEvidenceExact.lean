import ZilberPink.TraceEvidenceGrid

/-!
# Restriction of exact solutions to the network
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

namespace Net

variable {x : punctured P} (N : Net P A x)

def track (e : N.Edge) (F : ℂ → Mat r)
    (hF : ∀ t ∈ Icc (0:ℝ) 1, SolvesAt A B F (N.segment e t)) :
    Track A B (N.loc (N.source e)) (N.loc (N.target e)) where
  value := F ∘ N.segment e
  err := fun _ => 0
  cont := by
    intro t ht
    exact ((hF t ht).continuousAt.comp_of_eq (deriv_path _ _ t).continuousAt rfl).continuousWithinAt
  integrable := intervalIntegrable_const
  ode := by
    intro t ht
    rw [add_zero]
    exact ((hF t (Ioo_subset_Icc_self ht)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq t
      (deriv_path _ _ t) rfl

theorem smallErrors_of_edgeSolutions (T : N.Samples)
    (h : ∀ e i, ∃ F : ℂ → Mat r, (∀ t ∈ Icc (0:ℝ) 1, SolvesAt A B F (N.segment e t)) ∧
      F (N.loc (N.source e)) = T.value (N.source e) i ∧
      F (N.loc (N.target e)) = T.value (N.target e) (T.perm e i)) : N.SmallErrors B := by
  choose F hf hs ht using h
  let G : N.Grid B := ⟨T,fun e i => N.track e (F e i) (hf e i),
    fun e i => by simpa [track,segment,path] using hs e i,
    fun e i => by simpa [track,segment,path] using ht e i⟩
  intro ε he
  exact ⟨G,fun e => by simpa [Grid.mass,G,Track.mass,track] using he⟩

theorem smallErrors_of_solution (h : Solution P A B F) : N.SmallErrors B := by
  let T : N.Samples := ⟨1,by decide,fun w _ => F (N.loc w),fun _ => Equiv.refl _⟩
  exact N.smallErrors_of_edgeSolutions T fun e _ =>
    ⟨F,fun t ht => h _ (N.segment_avoids e t ht),rfl,rfl⟩

theorem smallErrors_iff_solution (ha : AnalyticOnNhd ℂ A (punctured P))
    (hb : AnalyticOnNhd ℂ B (punctured P)) : N.SmallErrors B ↔ ∃ F, Solution P A B F :=
  ⟨N.solution_of_smallErrors ha hb,fun ⟨_,h⟩ => N.smallErrors_of_solution h⟩

end Net
end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
