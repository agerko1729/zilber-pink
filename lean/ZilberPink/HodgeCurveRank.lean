import ZilberPink.HodgePatchesLocus
import ZilberPink.HodgeCurveClosure

/-!
# Relative openness of the marked locus at a point of full projected rank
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

variable {P' : Finset ℂ} {U : Variation (AffineLine.model P') r} {o : punctured P'}
    {R : Set (Path o o)} {g : Path o o → Path x x}
    {s : Fin l → Fin q} {w : Vec q} {O : Set (Vec q)}

variable {k : ℕ}

theorem marked_open_of_rank (A : Specialization.Chart u k) (h : k ≤ H.rank (aux d P.card b q))
    (ho : IsOpen O) (hu : u ∈ O) (hw : u ∈ parameterClosure w) (hs : deleted s u = P)
    (hr : R.Finite) (hv : Transported U o R V x g) :
    ∀ᶠ y in 𝓝 u, y ∈ parameterClosure u → y ∈ markedLocus U o R s w O := by
  let f := aux d P.card b q
  have he : f (source D 0) = u := aux_center D
  have hA : Specialization.Chart (f (source D 0)) k := he.symm ▸ A
  obtain ⟨J,hj,h₀,hh⟩ := H.full_projection hA (aux_regular D) h
  rw [he] at hj h₀ hh
  have ht := hj.continuousAt.tendsto
  rw [h₀] at ht
  have he := H.carries_equation (g '' R) (hr.image _) hv.2.2.2.2.1
  filter_upwards [hh,ht.eventually he,ht.eventually (parameter_near H ho hu hw hs)] with y hh he hp hy
  obtain ⟨hl,_,hy⟩ := hh hy
  change f (source D (J y)) ∈ O ∧ f (source D (J y)) ∈ parameterClosure w ∧
    deleted s (f (source D (J y))) = H.deleted (J y) at hp
  rw [hy] at hp
  exact ⟨hp.1,hp.2.1,hp.2.2.symm ▸ (hv.carriesEquation (he hl)).carries⟩

theorem marked_open_on_curve (hx : IsAlgebraic ℚ o.val) (hr : R.Finite) (ho : IsOpen O)
    (hu : u ∈ markedLocus U o R s w O) (h : u ∉ isolatedTuples q)
    (A : Specialization.Chart u k) (hk : k ≤ 1) :
    ∀ᶠ y in 𝓝 u, y ∈ parameterClosure u → y ∈ markedLocus U o R s w O := by
  obtain ⟨hu,hw,V,x,g,hg⟩ := hu
  have hx' : IsAlgebraic ℚ x.val := by rw [hg.1];exact hx
  obtain ⟨d,Y,Z,T,e,b,L,N,n,D,S,hS,H⟩ := exists_hodge_chart V x hx' u
  letI := hS
  exact marked_open_of_rank H A (hk.trans (rank_pos H hx' h)) ho hu hw rfl hr hg

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
