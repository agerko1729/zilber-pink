import ZilberPink.FilteredPolynomialNearby

/-!
# Constant framed monodromy and polarization in a filtered family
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

variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r}

/-- The moving generators test the framed monodromy. The level
maps also record the Gram matrix in the freely chosen initial
frame. On the entire chart the filtration is transverse and
isotropic for the presented horizontal form. -/
def LeafChart (C : Specialization.Chart p n) (W : Slots d l → Ring h) (Q B : FamilyMatrix h r)
    (v : Vec h → Fin l → ℂ) (a : Fin r → ℤ) (u : ℤ) (e : ℕ) (x : punctured P) :=
  ∃ (S : Set (Path x x)) (_ : Fintype S), ObservedSeparation S C (basis W) (gramData (atMark W Q e x.val)) ∧
    ∀ᶠ t in 𝓝 0, OnProfile (active C (basis W)) (v ∘ source C) t ∧ MovingTests (punctures (v ∘ source C) t) x S ∧
      data C W Q B v a u e t

theorem filtered_leaves (hc : C.Regular) (hI : Saturated (markingSlots h r) p)
    (hv : ∀ i, RegularOverAlgebraics C.g (fun t => v (source C t) i))
    (h : OnProfile (active C (basis W)) (v ∘ source C) 0) (he : punctures (v ∘ source C) 0 = P)
    (h₀ : data C W Q B v a u e 0) (hx : IsAlgebraic ℚ x.val) :
    LeafChart C W Q B v a u e x := by
  have hw : ∀ i, RegularOverAlgebraics C.g (fun t => basis W (source C t) i) := fun i => value_regular C (W i)
  have hM := marked_chart hc hI hw hv h he x hx
  have hd : (scalarPart (basis W (source C 0))).eval x.val ≠ 0 := by
    change (scalarPart (active C (basis W) 0)).eval _ ≠ 0
    rw [h.denominator,he,eval_polePolynomial]
    exact (poles_ne_zero _ _).mpr x.property
  obtain ⟨S,hS,hg,ht⟩ := hM.gram hc hI hw hv hx (atMark_regular C W Q (e := e) hx hd)
  refine ⟨S,hS,hg,?_⟩
  filter_upwards [ht,data_near C W Q B (ht.mono fun _ h => h.1) h₀] with t ht he
  exact ⟨ht.1,ht.2,he⟩

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
