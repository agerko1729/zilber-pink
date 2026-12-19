import ZilberPink.TannakianAnnihilator
import ZilberPink.TannakianFinite
import ZilberPink.ScottIrreducible
import ZilberPink.AOStabilizer

/-!
# Finite-dimensional span implies finiteness of an orbit of characters
-/

namespace ZilberPink.Tannakian

open Arithmetic Set
noncomputable section

variable {G K B : Type} [Group G] [Field K] {r : ℕ}

theorem finite_characters (ρ : B → G →* Square K r) (hρ : ∀ b, TraceSeparates (ρ b))
    (h : (Submodule.span K (range fun b => matrixTrace (ρ b))).FG) :
    (range fun b => matrixTrace (ρ b)).Finite := by
  obtain ⟨S,hS⟩ := finite_generators _ h
  refine finite_family _ h fun x => ?_
  obtain ⟨p,hp,he⟩ := common_annihilator ρ hρ S hS x
  obtain ⟨T,hT,f,hf⟩ := Scott.finite_similarity (fun b => ρ b x) p hp he
  haveI := hT
  choose a ha using fun j : range f => j.property
  refine (finite_range (fun j => (ρ (a j) x).trace)).subset ?_
  rintro _ ⟨b,rfl⟩
  let j : range f := ⟨f b,mem_range_self b⟩
  obtain ⟨Q,hQ,hQ'⟩ := hf (a j) b (ha j)
  exact ⟨j,Scott.trace_eq_of_similar hQ hQ'⟩

theorem separates_comp {ρ : G →* Square K r} (hρ : TraceSeparates ρ) (e : MulAut G) :
    TraceSeparates (ρ.comp e.toMonoidHom) := by
  intro X hX ht
  apply hρ X
  · refine Submodule.span_mono ?_ hX
    rintro _ ⟨g,rfl⟩
    exact mem_range_self (e g)
  intro g
  obtain ⟨y,rfl⟩ := e.surjective g
  exact ht y

theorem finite_traceOrbit_iff_fg (α : B → MulAut G) (ρ : G →* Square K r) (hρ : TraceSeparates ρ) :
    (traceOrbit α (matrixTrace ρ)).Finite ↔ (Submodule.span K (traceOrbit α (matrixTrace ρ))).FG :=
  ⟨Submodule.fg_span,finite_characters (fun b => ρ.comp (α b).toMonoidHom) (fun b => separates_comp hρ (α b))⟩

end
end ZilberPink.Tannakian
