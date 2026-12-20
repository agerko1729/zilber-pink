import ZilberPink.MotionReturnOmissions
import ZilberPink.PunctureAlignScott

/-!
# Only finitely many ordinary traces need to omit a disk
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

open AffineLine RiemannCover.Inertia Physical ScottMotion Energy.Characters LowerDimension

/-- A list detecting the whole character among representations of
this rank. Short words in any finite generating alphabet suffice. -/
def DetectsTraces (x : punctured P) (r : ℕ) (S : Set (Path x x)) :=
  S.Finite ∧ ∀ ρ τ : FundamentalGroup (punctured P) x →* Mat r,
    (∀ γ ∈ S, (ρ (.fromPath (.mk γ))).trace = (τ (.fromPath (.mk γ))).trace) →
      ∀ g, (ρ g).trace = (τ g).trace

theorem exists_detectsTraces (x : punctured P) (r : ℕ) : ∃ S, DetectsTraces x r S := finite_paths P x r

def OmitsDisks (V : Variation (model P) r) (x : punctured P) :=
  ∀ (A : ℂ → Mat r) (d : Fin r → ℤ) (R : Realization V A) (hn : NormalSplit P A d),
    ∃ S, DetectsTraces x r S ∧ ∀ γ ∈ S,
      ¬ FillsDisk (movingValues R hn γ) (V.loopMatrices (classicalLine P) x (.fromPath (.mk γ))).trace

theorem OmitsDisks.aligns (hc : OmitsDisks V x) (hx : IsAlgebraic ℚ x.val) : MotionAligns V x := by
  intro k n l p C A L u d R hn h₀ hL hv hi hp ha he S hS U hU
  have H : ChartData (A:=A) C R x L u := ⟨hx,h₀,hL,hv,hi,hp,ha,he⟩
  obtain ⟨T,⟨hT,ht⟩,hh⟩ := hc _ _ R hn
  exact H.align_of_finite hn T hT ht (fun γ hγ => (return_disk H hn γ).resolve_right (hh γ hγ)) S hS hU

theorem CountableTraces.omitsDisks (hV : CountableTraces V x) : OmitsDisks V x := by
  intro A d R hn
  obtain ⟨S,hs⟩ := exists_detectsTraces x r
  refine ⟨S,hs,fun γ _ hc => ?_⟩
  obtain ⟨K,hK,ht⟩ := hV _ _ R hn (.fromPath (.mk γ))
  have hh : movingValues R hn γ ⊆ K := by
    rintro _ ⟨σ,y,e,hy,hs,hm,rfl⟩
    exact ht σ y e hy hs hm
  exact (hc.mono hh).uncountable_im (hK.image Complex.im)


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
