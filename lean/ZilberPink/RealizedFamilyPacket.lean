import ZilberPink.RealizedFamilyConstruct

/-!
# The joint filtered family through a given integral variation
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

theorem exists_hodge_chart (V : Variation (AffineLine.model P) r) (x : punctured P)
    (hx : IsAlgebraic ℚ x.val) {k : ℕ} (y : Vec k) : HasPresentationChart V x y := by
  obtain ⟨d,W,R,e,b,Q,B,L,N,n,D,hs,hn,hf,hq,hQ,hB,hL,hN,hm,hD,hI,hret,hg,H⟩ := variation_leaves V x hx y
  exact construct_chart (x := x) (N := N) (e := e) R D hf hQ hB hN hm hD hI hret hg H

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
