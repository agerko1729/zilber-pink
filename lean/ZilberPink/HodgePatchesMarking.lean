import ZilberPink.GaugeFamilySeparated

/-!
# A transport with a specified target and specified moving generator paths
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

def Transported (V : Variation (AffineLine.model P) r) (x : punctured P) (S : Set (Path x x))
    {D : Finset ℂ} (U : Variation (AffineLine.model D) r) (y : punctured D) (f : Path x x → Path y y) :=
    y.val = x.val ∧ U.weight = V.weight ∧ U.label = V.label ∧ form U y = form V x ∧ Generates (f '' S) ∧
    ∀ γ ∈ S, (∀ t, (f γ t).val = (γ t).val) ∧
      U.loopMatrices (AffineLine.classicalLine D) y (.fromPath (.mk (f γ))) =
        V.loopMatrices (AffineLine.classicalLine P) x (.fromPath (.mk γ))

theorem transported_of_realized {D : Finset ℂ} {A T : ℂ → Mat r} {L : Mat r}
    (h : PolarizedRealization D A T x.val L V.weight V.label (form V x))
    (hS : MovingTests D x S) (hm : Matches V x S A L) :
    ∃ (U : Variation (AffineLine.model D) r) (y : punctured D) (f : Path x x → Path y y),
      Nonempty (Realization U A) ∧ Transported V x S U y f := by
  obtain ⟨hx,U,R,hw,hb,hq,he,_⟩ := h
  obtain ⟨y,f,hy,hg,hf⟩ := hS
  have hy' : y = ⟨x.val,hx⟩ := Subtype.ext hy
  subst y
  refine ⟨U,⟨x.val,hx⟩,f,⟨R⟩,rfl,hw,hb,hq,hg,fun γ hγ => ⟨hf γ hγ,?_⟩⟩
  have hh := R.returnMatrix_eq_betti (f γ)
  have h' : returnMatrix A (f γ) L = returnMatrix A γ L :=
    congrFun (framedReturn_eq_of_path (hf γ hγ) (fun t : ℂ × ℂ => A t.2) (fun _ => L)) 0
  rw [he,h'] at hh
  exact hh.symm.trans (hm γ hγ)

variable {J D : Finset ℂ} {U : Variation (AffineLine.model J) r} {y : punctured J}
    {T : Variation (AffineLine.model D) r} {z : punctured D} {f : Path x x → Path y y} {g : Path y y → Path z z}

theorem Transported.comp (h : Transported V x S U y f) (h' : Transported U y (f '' S) T z g) :
    Transported V x S T z (g ∘ f) := by
  obtain ⟨hx,hw,ha,hq,_,he⟩ := h
  obtain ⟨hx',hw',ha',hq',hg',he'⟩ := h'
  refine ⟨hx'.trans hx,hw'.trans hw,ha'.trans ha,hq'.trans hq,?_,?_⟩
  · rwa [image_comp]
  intro γ hγ
  obtain ⟨h₁,h₂⟩ := he γ hγ
  obtain ⟨h₃,h₄⟩ := he' (f γ) (mem_image_of_mem _ hγ)
  exact ⟨fun t => (h₃ t).trans (h₁ t),h₄.trans h₂⟩

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
