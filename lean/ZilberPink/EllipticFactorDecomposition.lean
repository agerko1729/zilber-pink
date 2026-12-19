import ZilberPink.CorrespondencePoint

/-!
# Projecting the Hodge filtration onto elliptic factors
-/

namespace ZilberPink.Legendre.Factors

open Coordinates UpperCharts Coupled Set Module
noncomputable section

variable {r : ℕ} {I : Type}

/-- The projections jointly detect the filtration on the point Lie algebra. -/
structure Decomposition (a : Fin r → ℤ) (H : Mat r) (u : I → ℂ) where
  basis : H.det ≠ 0
  pos : ∀ i, 0 < (u i).im
  q : I → MTQuotient r 2
  compatible : ∀ i, (q i).Compatible 1 a H label (splitting (u i))
  filtration : ∀ X ∈ lie (pointGroup 1 a H),
    X ∈ parabolicSpace a H ↔ ∀ i, (q i).l X ∈ parabolicSpace label (splitting (u i))

namespace Decomposition

variable {a : Fin r → ℤ} {H : Mat r} {u : I → ℂ} (P : Decomposition a H u)

abbrev J := lieSpace (rational_pointGroup 1 a H P.basis)

def coord (i : I) : Mat r →ₗ[ℂ] Mat 2 := (unrot (splitting (u i))).comp (P.q i).l

def lower : Mat r →ₗ[ℂ] (I → ℂ) where
  toFun X i := P.coord i X 1 0
  map_add' X Y := by ext; simp
  map_smul' c X := by ext; simp

def directions : Submodule ℂ (I → ℂ) := P.J.map P.lower

theorem lowers (X : Mat r) (i : I) :
    (P.q i).l X ∈ parabolicSpace label (splitting (u i)) ↔ P.lower X i = 0 :=
  lower_iff (polarized (P.pos i)).basis _

theorem finrank_directions :
    Filtered.rank (parabolicSpace a H) P.J = (finrank ℂ P.directions : ℤ) := by
  have hk : P.J ⊓ parabolicSpace a H = P.J ⊓ P.lower.ker := by
    ext X
    change (X ∈ P.J ∧ X ∈ parabolicSpace a H) ↔ X ∈ P.J ∧ P.lower X = 0
    constructor
    · rintro ⟨hx,hf⟩
      exact ⟨hx,funext fun i => (P.lowers X i).mp ((P.filtration X hx).mp hf i)⟩
    rintro ⟨hx,hf⟩
    exact ⟨hx,(P.filtration X hx).mpr fun i => (P.lowers X i).mpr (congrFun hf i)⟩
  have h := Filtered.map_add_kernel P.lower P.J
  unfold Filtered.rank directions
  rw [hk]
  omega

theorem active (i : I) : ¬ QuadraticSlope (u i) ↔ ∃ v ∈ P.directions, v i ≠ 0 := by
  rw [← lie_iff_quadratic (P.pos i),← (P.compatible i).image_lie P.basis (polarized (P.pos i)).basis]
  constructor
  · intro h
    obtain ⟨_,⟨X,hX,rfl⟩,hn⟩ := not_subset.mp h
    exact ⟨P.lower X,⟨X,hX,rfl⟩,mt (P.lowers X i).mpr hn⟩
  rintro ⟨_,⟨X,hX,rfl⟩,hn⟩ h
  exact hn ((P.lowers X i).mp (h ⟨X,hX,rfl⟩))

end Decomposition
end
end ZilberPink.Legendre.Factors
