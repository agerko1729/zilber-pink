import ZilberPink.MovingPuncturesArithmetic
import ZilberPink.FMEquivalence
import ZilberPink.PeriodDimension

/-!
# A transcendental isolated configuration requires infinite monodromy and period dimension one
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

theorem isolated_nonconstant (hi : P ∈ isolatedConfigurations) (hn : ¬ ∀ z ∈ P, IsAlgebraic ℚ z) :
    ∃ (r : ℕ) (V : Variation (AffineLine.model P) r) (z : AffineLine.Space P),
      (V.monodromyGroup z : Set (RationalChange r)).Infinite ∧ V.data.p (whole (AffineLine.Space P)) = 1 := by
  simp only [isolatedConfigurations,mem_iUnion] at hi
  obtain ⟨r,d,l,b,q,z,y,⟨hi,hc,⟨B,w,a,Q,hx,V,R,_,_,_,he,_⟩,hd⟩,rfl⟩ := hi
  let v := polesOf d l b q
  let t := base (size d l b q) r y
  let D := punctures v t
  let x : punctured D := ⟨z,hx⟩
  let m := AffineLine.of x.val x.property
  have hm : (V.monodromyGroup m : Set (RationalChange r)).Infinite := by
    intro hf
    have hu := IsolatedData.algebraic_of_finite (x:=x) (fun σ => punctures_act σ t) hd
      hc.fitted.logarithmicEnds R he hf (mem_algebraicClosure_iff.mp z.property) hi
    apply hn
    intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    exact hu _
  have ht : V.data.p (whole (AffineLine.Space D)) ≠ 0 :=
    fun h => hm (V.finite_monodromy_of_period_zero (AffineLine.smooth D) h m)
  have hl : V.data.p (whole (AffineLine.Space D)) ≤ 1 :=
    (V.period_le_sdim _).trans_eq (AffineLine.sdim_whole D)
  have h₀ : 0 ≤ V.data.p (whole (AffineLine.Space D)) := Int.natCast_nonneg _
  exact ⟨r,V,m,hm,show V.data.p (whole (AffineLine.Space D)) = 1 by omega⟩


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
