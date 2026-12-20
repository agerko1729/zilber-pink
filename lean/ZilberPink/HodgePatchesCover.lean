import ZilberPink.HodgePatchesLocus
import ZilberPink.HodgePatchesAux
import ZilberPink.HodgePatchesBaire

/-!
# A countable compact cover for the locus with prescribed marked monodromy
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

open ProjectionPatches

include H in
theorem contribution_of_chart {A : Set (Vec q)} (hx : IsAlgebraic ℚ x.val)
    (h : H.contributes (aux d P.card b q) A) : u ∈ contributions A := by
  apply group_subset d P.card b e hx
  let y := pack (allData Y (numbered P) b Z T u) L
  refine ⟨unmark N y,⟨P,x,V,y,n,D,N,S,inferInstance,H,rfl,rfl,aux_regular D,h⟩,?_⟩
  simp only [Function.comp_apply,unmark,preserves_base,y,base_pack,aux_read]

theorem marked_contribution (hx : IsAlgebraic ℚ o.val) (hr : R.Finite) (ho : IsOpen O)
    (hd : descentOn U o R s (markedLocus U o R s w O)) (hu : u ∈ markedLocus U o R s w O) :
    u ∈ contributions (markedLocus U o R s w O) := by
  obtain ⟨hu,hw,V,x,g,hg⟩ := hu
  have hx' : IsAlgebraic ℚ x.val := by rw [hg.1];exact hx
  obtain ⟨d,Y,Z,T,e,b,L,N,n,D,S,hS,H⟩ := exists_hodge_chart V x hx' u
  letI := hS
  exact contribution_of_chart H hx' (contributes_on H ho hu hw rfl hr hg hd)

theorem covered_locus (hx : IsAlgebraic ℚ o.val) (hr : R.Finite) (ho : IsOpen O)
    (hd : descentOn U o R s (markedLocus U o R s w O)) :
    Covered (markedLocus U o R s w O) (markedLocus U o R s w O) :=
  (covered_contributions _).mono (fun _ hu => marked_contribution hx hr ho hd hu)

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
