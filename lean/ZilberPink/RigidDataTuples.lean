import ZilberPink.RigidDataConnection

/-!
# Countable unmarked data at a fixed ordinary point
-/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Function Set Filter Coordinates PlaneVariation LogDegree Matrix
open PathCover PlaneFlag FrameTuple FreeCoordinates BoundaryFamily RealizedFamily GaugeFamily ArithmeticKernel
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {d : Fin r → ℤ} {W : Slots d l → Ring h}
    {v : Vec h → Fin l → ℂ} {y : Vec (h+r*r)} {P : Finset ℂ} {x : ℂ}

namespace RigidData
variable {b q : ℕ} {w : ℤ}

/-- Require an actual polarization and integral variation of the indicated weight.
Isolation is only required on projection, under the arithmetic relations of the tuple. -/
def Eligible (P : Finset ℂ) (x : ℂ) (w : ℤ) (d : Fin r → ℤ) (b q : ℕ)
    (y : Vec (size d P.card b q + r*r)) : Prop :=
  let W := primary d P.card b q
  let v := polesOf d P.card b q
  let s := base _ _ y
  punctures v s = P ∧ IsolatedData W v x y ∧ NormalSplit P (coeff W s) d ∧
    scalarPart (basis W s) = polePolynomial P ∧
    ∃ (B : ℂ → Mat r) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ),
      PolarizedRealization P (coeff W s) B x (FrameTuple.matrix _ _ y) w a Q

def tuples (P : Finset ℂ) (x : ℂ) (w : ℤ) (d : Fin r → ℤ) (b q : ℕ) :
    Set (Vec (size d P.card b q)) := base _ _ '' {y | Eligible P x w d b q y}

theorem countable_tuples : (tuples P x w d b q).Countable := by
  refine (countable_isolatedData (primary d P.card b q) (polesOf d P.card b q) x).mono ?_
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨y,hy.2.1,rfl⟩

/-- Only scalars in the unmarked tuples are tested. -/
def entries (P : Finset ℂ) (x : ℂ) (w : ℤ) (r q : ℕ) : Set ℂ :=
  ⋃ (d : Fin r → ℤ) (b : ℕ) (i : Fin (size d P.card b q)), (fun s => s i) '' tuples P x w d b q

theorem countable_entries : (entries P x w r q).Countable :=
  countable_iUnion fun _ => countable_iUnion fun _ => countable_iUnion fun _ => countable_tuples.image _

variable {s : Vec (size d P.card b q)}

theorem mem_entries (hs : s ∈ tuples P x w d b q) (i : Fin (size d P.card b q)) :
    s i ∈ entries P x w r q :=
  mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨i,s,hs,rfl⟩⟩⟩

theorem algebraic_entries (hp : ∀ p ∈ P, IsAlgebraic ℚ p)
    (ha : ∀ V : Variation (AffineLine.model P) r, V.weight = w → ArithmeticConnection V) :
    ∀ a ∈ entries P x w r q, IsAlgebraic ℚ a := by
  intro a h
  simp only [entries,mem_iUnion,mem_image,tuples] at h
  obtain ⟨d,b,i,_,⟨y,hy,rfl⟩,rfl⟩ := h
  obtain ⟨hv,hi,hn,hd,B,a,Q,hx,V,R,hV,_⟩ := hy
  exact (hi.connection_iff hx hp (fun _ ht => fixed_polesOf hp hv ht) hd hn R).mp (ha V hV) i

end RigidData

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
