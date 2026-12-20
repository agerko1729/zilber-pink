import ZilberPink.LowFamilyExtends
import ZilberPink.LowFamilyMoves

/-!
# A local variation above the entire prescribed parameter chart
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

namespace Exceptional

variable {y : Vec (h+r*r)} {z : ℂ}

variable {b : ℕ} {Y : Space d P.card} {Z T : PolMat r} {u : Vec q} {L : Mat r}
    {D : Specialization.Chart (pack (allData Y (numbered P) b Z T u) L) n}
    [Fintype S] (H : HodgeChart D (primary d P.card b q) (universalQ d P.card b q) (universalB d P.card b q)
      (polesOf d P.card b q) e V x N S)

open ProjectionPatches
variable {k : ℕ} (A : ParameterBall k q) {i : Vec k} {s : Fin l → Fin q}

theorem total_of_rank (hi : i ∈ A.U) (he : A.g i = u)
    (hs : deleted s u = P) (hr : k ≤ H.rank (aux d P.card b q))
    (hv : TotalFamily.NoHighFixed V.endomorphisms (AffineLine.of x.val x.property)) :
    ExtendsLocally V x (deleted s ∘ A.g) i := by
  obtain ⟨j,⟨E⟩⟩ := Specialization.exists_chart (A.g i)
  obtain ⟨h₁,h₂⟩ := A.compares hi E
  let f := aux d P.card b q
  have hu : f (source D 0) = u := aux_center D
  have hr' : k ≤ j := hr.trans (project_rank_le H (he ▸ E))
  have E' : Specialization.Chart (f (source D 0)) j := (he.trans hu.symm) ▸ E
  obtain ⟨J,hJ,h₀,hh⟩ := H.full_projection E' (aux_regular D) (h₁.trans hr)
  rw [hu.trans he.symm] at hJ h₀ hh
  have ha : AnalyticAt ℂ (J ∘ A.g) i := hJ.comp (A.analytic i hi)
  have h₀' : (J ∘ A.g) i = 0 := h₀
  have ht := ha.continuousAt.tendsto
  rw [h₀'] at ht
  have hp := parameter_near H isOpen_univ (mem_univ _) (show u ∈ parameterClosure u from fun _ _ h => h) hs
  refine H.extends_locally ha h₀' ?_ hv
  filter_upwards [h₂ hr',(A.analytic i hi).continuousAt.eventually hh,ht.eventually hp] with y hy hh hp
  obtain ⟨hl,_,hy⟩ := hh hy
  exact ⟨hl,hp.2.2.symm.trans (congrArg (deleted s) hy)⟩

theorem total_off_low (hx : IsAlgebraic ℚ x.val) (hi : i ∈ A.U) (hs : deleted s (A.g i) = P)
    (hr : A.g i ∉ lowTuples q k) (hv : TotalFamily.NoHighFixed V.endomorphisms (AffineLine.of x.val x.property)) :
    ExtendsLocally V x (deleted s ∘ A.g) i := by
  obtain ⟨d,Y,Z,T,e,b,L,N,n,D,S,hS,H⟩ := exists_hodge_chart V x hx (A.g i)
  letI := hS
  exact total_of_rank H A hi rfl hs (project_rank_ge H hx hr) hv

theorem moving_total_off_low (hx : IsAlgebraic ℚ x.val) (hi : i ∈ A.U) (hs : deleted s (A.g i) = P)
    (hr : A.g i ∉ lowTuples q k) {z : AffineLine.Space P} (M : V.MonodromySplit (AffineLine.smooth P) z) :
    ExtendsLocally M.moving.variation x (deleted s ∘ A.g) i :=
  total_off_low A hx hi hs hr (TotalFamily.noHighFixed_of_full rfl M.fullLie.endomorphisms _)

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
