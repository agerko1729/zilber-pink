import ZilberPink.FramedDataLevels

/-!
# Holding a bilinear form fixed in the transported marking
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

def gramValue (Q : Vec h → Mat r) (z : Vec (h+r*r)) :=
  let L := FrameTuple.matrix h r z
  L.transpose * Q (base h r z) * L

def gramData (Q : Vec h → Mat r) (z : Vec (h+r*r)) : Vec (r*r) :=
  fun k => gramValue Q z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem gram_inj {Q : Vec h → Mat r} {z y : Vec (h+r*r)} (he : gramData Q z = gramData Q y) :
    gramValue Q z = gramValue Q y := by
  ext i j
  simpa only [gramData,Equiv.symm_apply_apply] using congrFun he (finProdFinEquiv (i,j))

theorem gram_change (Q : Vec h → Mat r) (N : Mat r) (z : Vec (h+r*r)) :
    gramValue Q (changeMark N z) = N.transpose * gramValue Q z * N := by
  simp only [gramValue,changeMark,matrix_pack,base_pack,transpose_mul,mul_assoc]

theorem gram_covariant (Q : Vec h → Mat r) : Covariant (gramData Q) := by
  intro N _ z y he
  funext k
  simp only [gramData,gram_change,gram_inj he]

theorem gram_regular {Q : Vec h → Mat r} (hQ : ArithmeticKernel.Regular C (Q ∘ source C)) :
    ∀ i, RegularOverAlgebraics C.g (fun t => gramData Q (C.g t) i) := by
  have hL : ArithmeticKernel.Regular C (FrameTuple.matrix h r ∘ C.g) :=
    FrameTuple.regular_matrix h r C.g
  have ht : ArithmeticKernel.Regular C (fun t => (FrameTuple.matrix h r (C.g t)).transpose) :=
    fun i j => hL j i
  exact fun i => ((ht.mul hQ).mul hL) _ _

/-- Monodromy and Gram-matrix observables have joint projected
level charts and arithmetic separation. Only the unmarked data
at the starting presentation have to be algebraic. -/
theorem MarkedChart.gram (H : MarkedChart C w v x) (hc : C.Regular) (hI : Saturated (markingSlots h r) p)
    (hw : ∀ i, RegularOverAlgebraics C.g (fun t => w (source C t) i))
    (hv : ∀ i, RegularOverAlgebraics C.g (fun t => v (source C t) i)) (hx : IsAlgebraic ℚ x.val)
    {Q : Vec h → Mat r} (hQ : ArithmeticKernel.Regular C (Q ∘ source C)) :
    ∃ (S : Set (Path x x)) (_ : Fintype S), ObservedSeparation S C w (gramData Q) ∧
      ∀ᶠ t in 𝓝 0, OnProfile (active C w) (v ∘ source C) t ∧ MovingTests (punctures (v ∘ source C) t) x S := by
  obtain ⟨S,hS,_,_,_,hp⟩ := H
  letI := hS
  exact ⟨S,hS,observed_separation hc hI hw hv hx hp (gram_covariant Q) (gram_regular hQ),
    hp.mono fun _ h => ⟨h.1,h.2.1⟩⟩

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
