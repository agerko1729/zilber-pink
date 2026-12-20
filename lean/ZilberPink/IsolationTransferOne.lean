import ZilberPink.IsolationTransferLow
import ZilberPink.IntegralCentersPoles

/-!
# Every scalar in a deficient one-parameter tuple occurs in isolated integral data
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

theorem allEntries_of_low {j : ℕ} {u : Vec q} (hu : u ∈ lowTuples q j) (hj : j ≤ 1) (i : Fin q) :
    u i ∈ RigidData.allEntries := by
  simp only [lowTuples,mem_iUnion] at hu
  obtain ⟨r,d,l,b,e,z,_,⟨P,x,V,p,n,C,N,S,hS,H,hz,rfl,hf,hr⟩,rfl⟩ := hu
  letI := hS
  have hx : IsAlgebraic ℚ x.val := hz.symm ▸ mem_algebraicClosure_iff.mp z.property
  have h₀ : H.rank (aux d l b q) = 0 := Nat.lt_one_iff.mp (hr.trans_le hj)
  have hh := (H.isolated_iff hf).mp h₀
  obtain ⟨t,⟨hl,hp⟩,he⟩ := ((H.approach_isolated_polarized hx).and_eventually hh).exists
  have ht := he hl
  change aux d l b q (source C t) = aux d l b q (source C 0) at ht
  simp only [source,Function.comp_apply,C.center] at ht
  simp only [Function.comp_apply,base_unmark,← ht]
  exact (base_unmark N (C.g t)) ▸ RigidData.mem_allEntries hx hp (entryIdx d l b q (.inr (.inr i)))


end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
