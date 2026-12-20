import ZilberPink.IsolationTransferEvaluation

/-!
# Lifting the unmarked specializations of a new equation through a rational horizontal comparison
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

variable {Y : Slots f i → Ring m} {s : Fin l → Fin h} {u : Fin i → Fin m}
    {z : Vec (m+r*r)} {T : PolMat r}

theorem lift_equations (x : punctured P) (hp : Finset.univ.image (base h r p ∘ s) = P)
    (hz : Finset.univ.image (base m r z ∘ u) = P)
    (h₁ : scalarPart (basis W (base h r p)) = polePolynomial P)
    (h₂ : scalarPart (basis Y (base m r z)) = polePolynomial P)
    (hG : Horizontal P (coeff W (base h r p)) (coeff Y (base m r z)) (overPoles P e T)) :
    ∃ (K : Vec m → Vec h) (G : Vec m → ℂ → Mat r),
      ContinuousAt K (base m r z) ∧ K (base m r z) = base h r p ∧
      ContinuousAt (fun a => G a x.val) (base m r z) ∧ G (base m r z) = overPoles P e T ∧
      ∀ᶠ t in 𝓝 (base m r z), Specialization.Specializes (base m r z) t →
        scalarPart (basis Y t) = polePolynomial (Finset.univ.image (t ∘ u)) →
        Specialization.Specializes (base h r p) (K t) ∧
        (∀ i j, base h r p i = base m r z j → K t i = t j) ∧
        Finset.univ.image (K t ∘ s) = Finset.univ.image (t ∘ u) ∧
        Horizontal (Finset.univ.image (t ∘ u)) (coeff W (K t)) (coeff Y t) (G t) := by
  obtain ⟨k,a,π,σ,U,hπ,hσ,hU⟩ := enlarge_pair p z T
  let X := embed π W
  let Z := embed σ Y
  let α := π ∘ Fin.castAdd (r*r)
  let β := σ ∘ Fin.castAdd (r*r)
  have ha : a ∘ α = base h r p := congrArg (base h r) hπ
  have hb : a ∘ β = base m r z := congrArg (base m r) hσ
  have hX (c) : coeff X c = coeff W (c ∘ α) := coeff_embed c π W
  have hZ (c) : coeff Z c = coeff Y (c ∘ β) := coeff_embed c σ Y
  have hD (c) : scalarPart (basis Z c) = scalarPart (basis Y (c ∘ β)) := congrArg scalarPart (basis_embed σ Y c)
  have hd : scalarPart (basis X a) = polePolynomial P := by rw [show X = embed π W from rfl,basis_embed,hπ,h₁]
  have hd' : scalarPart (basis Z a) = polePolynomial P := by rw [hD,hb,h₂]
  have hf : Horizontal P (coeff X a) (coeff Z a) (overPoles P e (atBase U a)) := by rwa [hX,hZ,ha,hb,hU]
  have hu : Finset.univ.image (a ∘ (α ∘ s)) = Finset.univ.image (a ∘ (β ∘ u)) := by
    change Finset.univ.image ((a ∘ α) ∘ s) = Finset.univ.image ((a ∘ β) ∘ u)
    rw [ha,hb,hp,hz]
  obtain ⟨J,hJ,he,hh⟩ := LowerDimension.lift_projection a β
  rw [hb] at hJ he hh
  let K := fun t => J t ∘ α
  let G := read Z U e ∘ J
  refine ⟨K,G,continuousAt_pi.mpr fun i => continuousAt_pi.mp hJ.continuousAt (α i),
    by simp only [K,he,ha],(continuous_read Z U e a hd' x).comp_of_eq hJ.continuousAt he,?_,?_⟩
  · simp only [G,Function.comp_apply,he,read_eq Z U e a hd',hU]
  filter_upwards [hh] with t ht hs hden
  obtain ⟨hsp,he⟩ := ht hs
  have hden' : scalarPart (basis Z (J t)) = polePolynomial (Finset.univ.image (t ∘ u)) := by rw [hD,he,hden]
  have hz := transport hsp hd hd' hden' hf
  rw [hX,hZ,he,← read_eq Z U e _ hden'] at hz
  have hv := specializes_proj α hsp
  rw [ha] at hv
  have hi := transfer_sites hu hsp
  change Finset.univ.image ((J t ∘ α) ∘ s) = Finset.univ.image ((J t ∘ β) ∘ u) at hi
  rw [he] at hi
  refine ⟨hv,?_,hi,hz⟩
  intro i j hij
  have heq : a (α i) = a (β j) := (congrFun ha i).trans (hij.trans (congrFun hb j).symm)
  exact (LowerDimension.specializes_equal hsp heq).trans (congrFun he j)

end IsolationTransfer

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
