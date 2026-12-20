import ZilberPink.ClosedFamilySample
import ZilberPink.FirstMonodromyGenerators

/-! Loop matrices on the common generators determine the integral
representation on the entire limiting fundamental group. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open PathCover AffineLine Fuchsian.Infinitesimal Arithmetic

variable {P D : Finset ℂ} {x : punctured P} {y : punctured D}

def onClassical (x : punctured P) : FundamentalGroup (punctured P) x →* (model P).Loops (mark x) :=
  FundamentalGroup.map ⟨classicalLine P,(classicalLine P).continuous⟩ x

theorem onto_classical : Surjective (onClassical x) := by
  intro g
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  let δ : Path x x := γ.map (classicalLine P).symm.continuous
  have he : δ.map (classicalLine P).continuous = γ := by ext t; rfl
  exact ⟨.fromPath (.mk δ),(congrArg (fun σ => FundamentalGroup.fromPath (.mk σ)) he).trans hγ⟩

theorem cast_classical (V : Variation (model P) r) (g : FundamentalGroup (punctured P) x) :
    imageMatrix (A:=plane P) (V.integerPiMatrices (mark x)) (onClassical x g) =
      V.loopMatrices (classicalLine P) x g := V.integerPiMatrices_cast (mark x) _

def Sample.matrices (s : Sample x w a Q) := s.V.loopMatrices (s.e.trans (classicalLine s.D)) x

theorem Sample.matrices_path (s : Sample x w a Q) (γ : Path x x) :
    s.matrices (.fromPath (.mk γ)) =
      s.V.loopMatrices (classicalLine s.D) (s.e x) (.fromPath (.mk (γ.map s.e.continuous))) := rfl

theorem Sample.cast (s : Sample x w a Q) (g : FundamentalGroup (punctured P) x) :
    imageMatrix (A:=plane P) s.rep (onClassical x g) = s.matrices g := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  exact s.V.integerPiMatrices_cast (mark (s.e x)) _

theorem Sample.range_eq (s : Sample x w a Q) : Set.range (imageMatrix (A:=plane P) s.rep) = Set.range s.matrices := by
  ext M
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨h,rfl⟩ := onto_classical g
    exact ⟨h,(s.cast h).symm⟩
  rintro ⟨h,rfl⟩
  exact ⟨_,s.cast h⟩

theorem Sample.rep_eq {S : Set (Path x x)} (s t : Sample x w a Q) (hS : Generates S)
    (he : ∀ γ ∈ S, s.matrices (.fromPath (.mk γ)) = t.matrices (.fromPath (.mk γ))) : s.rep = t.rep := by
  have hh (g : FundamentalGroup (punctured P) x) : s.matrices g = t.matrices g := by
    have hg : g ∈ Submonoid.closure ((fun γ => FundamentalGroup.fromPath (.mk γ)) '' S) := by rw [hS]; trivial
    induction hg using Submonoid.closure_induction with
    | mem _ h => obtain ⟨γ,hγ,rfl⟩ := h; exact he γ hγ
    | one => rw [map_one,map_one]
    | mul _ _ _ _ h₁ h₂ => rw [map_mul,map_mul,h₁,h₂]
  apply MonoidHom.ext
  intro g
  obtain ⟨u,rfl⟩ := onto_classical g
  apply Matrix.map_injective (f:=Int.castRingHom ℂ) Int.cast_injective
  exact (s.cast u).trans ((hh u).trans (t.cast u).symm)

theorem range_subset {S : Set (Path x x)} (hS : Generates S) (ρ : FundamentalGroup (punctured P) x →* Mat r)
    (σ : FundamentalGroup (punctured D) y →* Mat r)
    (he : ∀ γ ∈ S, ρ (.fromPath (.mk γ)) ∈ Set.range σ) : Set.range ρ ⊆ Set.range σ := by
  rintro _ ⟨g,rfl⟩
  have hg : g ∈ Submonoid.closure ((fun γ => FundamentalGroup.fromPath (.mk γ)) '' S) := by rw [hS]; trivial
  induction hg using Submonoid.closure_induction with
  | mem _ h => obtain ⟨γ,hγ,rfl⟩ := h; exact he γ hγ
  | one => exact ⟨1,(map_one _).trans (map_one _).symm⟩
  | mul _ _ _ _ h₁ h₂ =>
    obtain ⟨u,hu⟩ := h₁
    obtain ⟨v,hv⟩ := h₂
    exact ⟨u*v,by rw [map_mul,hu,hv,map_mul]⟩

end
end ZilberPink.Coordinates.ClosedFamily
