import ZilberPink.ClosedFamilyWindows
import ZilberPink.ClosedFamilyPaths
import ZilberPink.TotalFamilyFixed
import ZilberPink.MRSpan

/-! Closedness at injective configurations on which the prescribed
paths remain a set of based generators. -/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Set Filter Function Matrix Coordinates ClosedFamily PathCover AffineLine BoundaryFamily
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {P : Finset ℂ} {x : punctured P} {S : Set (Path x x)}
    {V : Variation (model P) r} {B : Mat r} {l : ℕ} {u : Fin l → ℂ}

theorem Carries.of_closure (hs : S.Finite) (hg : Generates S)
    (hm : MovingTests (Finset.univ.image u) x S) (hi : Injective u)
    (hB : Polarized V.weight V.label (form V x) B)
    (hb : torusOperator V.weight V.label B Complex.I ∈ Submodule.span ℂ (Set.range (V.loopMatrices (classicalLine P) x)))
    (hu : u ∈ closure {v | Carries V x S (Finset.univ.image v)}) :
    Carries V x S (Finset.univ.image u) := by
  let D := Finset.univ.image u
  obtain ⟨y,f,hy,hf,hpath⟩ := hm
  obtain ⟨s,_,he⟩ := sample hs hy hpath hi rfl hu isClosed_empty (empty_subset _)
  have ht : Set.range (V.loopMatrices (classicalLine P) x) ⊆ Set.range (imageMatrix (A:=plane D) s.rep) := by
    rw [s.range_eq]
    exact ClosedFamily.range_subset hg _ _ (fun γ hγ => ⟨_,he γ hγ⟩)
  have hk (K : Set ℂ) (hK : IsClosed K) (hK' : K ⊆ punctured D) :
      ∃ t : ClosedFamily.Sample y V.weight V.label (form V x), t.rep = s.rep ∧ t.Fixes K := by
    obtain ⟨t,ht,hg⟩ := sample hs hy hpath hi rfl hu hK hK'
    refine ⟨t,t.rep_eq s hf ?_,ht⟩
    rintro δ ⟨γ,hγ,rfl⟩
    exact (hg γ hγ).trans (he γ hγ).symm
  obtain ⟨W,hw,ha,hq,hr⟩ := realize_windows hB (Submodule.span_mono ht hb) hk
  refine ⟨W,y,f,hy,hw,ha,hq,hf,fun γ hγ => ⟨hpath γ hγ,?_⟩⟩
  rw [←cast_classical W,hr,s.cast,he γ hγ]

theorem weil_mem_loop_span {z : AffineLine.Space P} (h : V.FullMonodromyLie (smooth P) z) (x : punctured P) :
    torusOperator V.weight V.label (V.H (ClosedFamily.mark x) (ClosedFamily.mark x)) Complex.I ∈
      Submodule.span ℂ (Set.range (V.loopMatrices (classicalLine P) x)) := by
  rw [V.loopMatrices_range]
  apply V.algebraicMonodromy_le_loopSpan
  exact h.torus_le_at _ (torusOperator_mem _ _ _ (V.polarized _ _ (V.covers _)).basis Complex.I_ne_zero)

theorem Carries.of_closure_full {z : AffineLine.Space P} (h : V.FullMonodromyLie (smooth P) z)
    (hs : S.Finite) (hg : Generates S) (hm : MovingTests (Finset.univ.image u) x S) (hi : Injective u)
    (hu : u ∈ closure {v | Carries V x S (Finset.univ.image v)}) :
    Carries V x S (Finset.univ.image u) :=
  of_closure hs hg hm hi (V.polarized _ _ (V.covers _)) (weil_mem_loop_span h x) hu

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
