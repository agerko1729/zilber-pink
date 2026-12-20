import ZilberPink.IsolationTransferFixed
import ZilberPink.RigidDataAll

/-!
# Any isolated scalar can be transferred to an arbitrary presentation of its variation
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

open GaugeFamily
namespace IsolationTransfer
variable {f : Fin r → ℤ} {i k m : ℕ} {D : Finset ℂ}

def Witness (V : Variation (AffineLine.model P) r) (x : punctured P) (a : ℂ) :=
  ∃ (d : Fin r → ℤ) (h l : ℕ) (W : Slots d l → Ring h) (s : Fin l → Fin h) (p : Vec (h+r*r)),
    IsolatedData W (fun b => b ∘ s) x.val p ∧ Finset.univ.image (base h r p ∘ s) = P ∧
    scalarPart (basis W (base h r p)) = polePolynomial P ∧ NormalSplit P (coeff W (base h r p)) d ∧
    (∃ R : Realization V (coeff W (base h r p)), ConjugateReturn.initial x R = FrameTuple.matrix h r p) ∧
    a ∈ range (base h r p)

theorem witness_of_entry {a : ℂ} (h : a ∈ RigidData.allEntries) :
    ∃ (P : Finset ℂ) (r : ℕ) (V : Variation (AffineLine.model P) r) (x : punctured P),
      IsAlgebraic ℚ x.val ∧ Witness V x a := by
  simp only [RigidData.allEntries,mem_iUnion] at h
  obtain ⟨r,d,l,b,q,z,i,y,⟨hi,hn,⟨B,w,α,Q,hz,V,R,_,_,_,he,_⟩,hd⟩,rfl⟩ := h
  let s := fun j : Fin l => Fintype.equivFin (Packet d l (count r b q)) (.inr (.inl j))
  exact ⟨_,r,V,⟨z,hz⟩,mem_algebraicClosure_iff.mp z.property,
    d,_,l,primary d l b q,s,y,hi,rfl,hd,hn,⟨R,he⟩,i,rfl⟩

theorem Witness.fixed {a : ℂ} (ha : Witness V x a) {s : Fin l → Fin h}
    (hp : BasedPresentation W (fun t => t ∘ s) V x p) {j : Fin h} (he : base h r p j = a) :
    ∀ᶠ t in 𝓝 p, Specialization.Specializes (base h r p) (base h r t) →
      IntegralAt W (fun b => b ∘ s) x.val t → base h r t j = a := by
  obtain ⟨_,_,_,_,_,_,hi,h₀,hd,hn,⟨R,hR⟩,i,hv⟩ := ha
  filter_upwards [fixed_near hi h₀ hd hn R hR hp] with t ht hs hu
  exact ((ht hs hu).1 i j (hv.trans he.symm)).trans he

end IsolationTransfer

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
