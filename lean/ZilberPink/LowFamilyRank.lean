import ZilberPink.LowFamilyTuples
import ZilberPink.HodgeCurveRank

/-!
# Integral variations move in every parameter direction outside the exceptional images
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

variable {j k : ℕ}

theorem project_rank_ge (hx : IsAlgebraic ℚ x.val) (h : u ∉ lowTuples q j) :
    j ≤ H.rank (aux d P.card b q) := by
  by_contra! hw
  apply h
  apply lowGroup_subset d P.card b e hx
  let y := pack (allData Y (numbered P) b Z T u) L
  refine ⟨unmark N y,⟨P,x,V,y,n,D,N,S,inferInstance,H,rfl,rfl,aux_regular D,hw⟩,?_⟩
  simp only [Function.comp_apply,unmark,preserves_base,y,base_pack,aux_read]

theorem project_rank_le (A : Specialization.Chart u k) :
    H.rank (aux d P.card b q) ≤ k := by
  let f := aux d P.card b q
  have he : f (source D 0) = u := aux_center D
  have hA : Specialization.Chart (f (source D 0)) k := he.symm ▸ A
  exact (H.separation.1.liftable (f := f ∘ source D) hA (aux_regular D)).1

theorem relation_dimension_ge (hx : IsAlgebraic ℚ o.val) (h : u ∉ lowTuples q j)
    (A : Specialization.Chart u k) (U : Variation (AffineLine.model P') r) : j ≤ k := by
  obtain ⟨d,Y,Z,T,e,b,L,N,n,D,S,hS,H⟩ := exists_hodge_chart U o hx u
  letI := hS
  exact (project_rank_ge H hx h).trans (project_rank_le H A)

theorem marked_open (hx : IsAlgebraic ℚ o.val) (hr : R.Finite) (ho : IsOpen O)
    (hu : u ∈ markedLocus U o R s w O) (h : u ∉ lowTuples q j)
    (A : Specialization.Chart u k) (hk : k ≤ j) :
    ∀ᶠ y in 𝓝 u, y ∈ parameterClosure u → y ∈ markedLocus U o R s w O := by
  obtain ⟨hu,hw,V,x,g,hg⟩ := hu
  have hx' : IsAlgebraic ℚ x.val := by rw [hg.1];exact hx
  obtain ⟨d,Y,Z,T,e,b,L,N,n,D,S,hS,H⟩ := exists_hodge_chart V x hx' u
  letI := hS
  exact marked_open_of_rank H A (hk.trans (project_rank_ge H hx' h)) ho hu hw rfl hr hg

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
