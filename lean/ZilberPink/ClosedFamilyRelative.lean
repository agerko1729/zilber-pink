import ZilberPink.ClosedFamilyClosure
import ZilberPink.ClosedFamilyFixed

/-! Closedness inside the space of marked configurations with the
same ordinary generators. A single large monodromy fiber suffices. -/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Set Filter Function Matrix Coordinates ClosedFamily PathCover AffineLine BoundaryFamily
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {P : Finset ℂ} {x : punctured P} {S : Set (Path x x)}
    {V : Variation (model P) r} {B : Mat r} {l : ℕ} {u : Fin l → ℂ}

theorem Carries.of_tendsto {I : Type*} {f : Filter I} [f.NeBot] {v : I → Fin l → ℂ}
    (hs : S.Finite) (hg : Generates S)
    (hm : MovingTests (Finset.univ.image u) x S) (hi : Injective u)
    (hB : Polarized V.weight V.label (form V x) B)
    (hb : torusOperator V.weight V.label B Complex.I ∈ Submodule.span ℂ (Set.range (V.loopMatrices (classicalLine P) x)))
    (ht : Tendsto v f (𝓝 u)) (hu : ∀ᶠ i in f, Carries V x S (Finset.univ.image (v i))) :
    Carries V x S (Finset.univ.image u) :=
  of_closure hs hg hm hi hB hb (mem_closure_of_tendsto ht hu)

def MarkedConfigurations (x : punctured P) (S : Set (Path x x)) (l : ℕ) : Set (Fin l → ℂ) :=
  {u | Injective u ∧ MovingTests (Finset.univ.image u) x S}

theorem isClosed_carries (hs : S.Finite) (hg : Generates S)
    (hB : Polarized V.weight V.label (form V x) B)
    (hb : torusOperator V.weight V.label B Complex.I ∈ Submodule.span ℂ (Set.range (V.loopMatrices (classicalLine P) x)))
    (l : ℕ) : IsClosed {u : MarkedConfigurations x S l | Carries V x S (Finset.univ.image u.val)} := by
  let C := {v : Fin l → ℂ | Carries V x S (Finset.univ.image v)}
  have he : {u : MarkedConfigurations x S l | Carries V x S (Finset.univ.image u.val)} =
      Subtype.val ⁻¹' closure C := by
    ext u
    exact ⟨fun hu => subset_closure (s:=C) hu,Carries.of_closure hs hg u.property.2 u.property.1 hB hb⟩
  rw [he]
  exact isClosed_closure.preimage continuous_subtype_val

theorem isClosed_carries_of_noHigh (hv : TotalFamily.NoHighFixed V.endomorphisms (ClosedFamily.mark x))
    (hs : S.Finite) (hg : Generates S) (l : ℕ) :
    IsClosed {u : MarkedConfigurations x S l | Carries V x S (Finset.univ.image u.val)} :=
  isClosed_carries hs hg (V.polarized _ _ (V.covers _)) (torus_mem_span_of_noHigh hv Complex.I_ne_zero) l

theorem isClosed_carries_of_full {z : AffineLine.Space P} (h : V.FullMonodromyLie (smooth P) z)
    (hs : S.Finite) (hg : Generates S) (l : ℕ) :
    IsClosed {u : MarkedConfigurations x S l | Carries V x S (Finset.univ.image u.val)} :=
  isClosed_carries hs hg (V.polarized _ _ (V.covers _)) (weil_mem_loop_span h x) l

theorem isClosed_carries_of_irreducible (h : Scott.Irreducible (V.piMatrices ((model P).point (ClosedFamily.mark x))))
    (hs : S.Finite) (hg : Generates S) (l : ℕ) :
    IsClosed {u : MarkedConfigurations x S l | Carries V x S (Finset.univ.image u.val)} :=
  isClosed_carries_of_noHigh (TotalFamily.noHighFixed_of_irreducible h) hs hg l

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
