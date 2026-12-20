import ZilberPink.RigidDataFactor

/-!
# Remembering the initial coefficients as auxiliary variables
-/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Function Set Filter Coordinates PlaneVariation LogDegree Matrix
open PathCover PlaneFlag FrameTuple FreeCoordinates BoundaryFamily RealizedFamily GaugeFamily ArithmeticKernel
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {d : Fin r → ℤ} {W : Slots d l → Ring h}
    {v : Vec h → Fin l → ℂ} {y : Vec (h+r*r)} {P : Finset ℂ} {x : ℂ}

namespace RigidData

abbrev width (d : Fin r → ℤ) (l h : ℕ) := size d (l+1) 0 h

def recoverSlot (d : Fin r → ℤ) (l h : ℕ) (i : Fin h) : Fin (width d l h) :=
  entryIdx d (l+1) 0 h (.inr (.inr i))

def firstPole (d : Fin r → ℤ) (l b q : ℕ) (i : Fin l) : Fin (size d l b q) :=
  Fintype.equivFin (Packet d l (count r b q)) (.inr (.inl i))

variable (W : Slots d l → Ring h) (π : Fin l → Fin h) (F : Ring h)

def expandPoly : Fin (width d l h) → Ring h :=
  let extra : Indices r 0 h → Ring h := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) MvPolynomial.X)
  let f : Packet d (l+1) (count r 0 h) → Ring h :=
    Sum.elim (factorSlots W F) (Sum.elim (Fin.cons F (MvPolynomial.X ∘ π)) (extra ∘ (Fintype.equivFin _).symm))
  f ∘ (Fintype.equivFin _).symm

def expand (s : Vec h) : Vec (width d l h) := Specialization.value s ∘ expandPoly W π F

variable (s : Vec h)

theorem recover_expand : expand W π F s ∘ recoverSlot d l h = s := by
  funext i
  simp only [Function.comp_apply,expand,expandPoly,recoverSlot,entryIdx,Equiv.symm_apply_apply,Sum.elim_inr]
  exact MvPolynomial.eval₂_X ..

theorem basis_expand : basis (primary d (l+1) 0 h) (expand W π F s) =
    factorSlots (basis W s) (Specialization.value s F) := by
  rw [basis_primary]
  change _ = factorSlots (Specialization.value s ∘ W) _
  rw [← map_factorSlots]
  funext i
  simp only [payloadSystem,slot,expand,expandPoly,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl]

theorem poles_expand : polesOf d (l+1) 0 h (expand W π F s) = Fin.cons (Specialization.value s F) (s ∘ π) := by
  funext i
  simp only [polesOf,payloadPoles,slot,expand,expandPoly,Function.comp_apply,Equiv.symm_apply_apply,
    Sum.elim_inr,Sum.elim_inl]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero,Fin.cons_zero]
  rw [Fin.cons_succ,Fin.cons_succ,Function.comp_apply,Function.comp_apply]
  exact MvPolynomial.eval₂_X ..

theorem punctures_expand : punctures (polesOf d (l+1) 0 h) (expand W π F s) =
    insert (Specialization.value s F) (punctures (fun t => t ∘ π) s) := by
  unfold punctures
  rw [poles_expand]
  ext a
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert]
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Or.inl (Fin.cons_zero ..)
    exact Or.inr ⟨j,by rw [Fin.cons_succ]⟩
  rintro (rfl|⟨j,rfl⟩)
  · exact ⟨0,Fin.cons_zero ..⟩
  exact ⟨j.succ,Fin.cons_succ ..⟩

theorem coeff_expand {z : ℂ} (hz : z ≠ Specialization.value s F) :
    coeff W s z = coeff (primary d (l+1) 0 h) (expand W π F s) z := by
  unfold coeff
  rw [basis_expand,system_factor _ _ hz]

/-- All specialized tuples remain on the graph of the same polynomial map. -/
theorem specializes_expand {t : Vec (width d l h)} (ht : Specialization.Specializes (expand W π F s) t) :
    Specialization.Specializes s (t ∘ recoverSlot d l h) ∧ t = expand W π F (t ∘ recoverSlot d l h) := by
  have he := specializes_proj (recoverSlot d l h) ht
  rw [recover_expand] at he
  refine ⟨he,funext fun i => ?_⟩
  have hi := ht (MvPolynomial.X i - MvPolynomial.rename (recoverSlot d l h) (expandPoly W π F i))
  simp only [MvPolynomial.eval₂_sub,MvPolynomial.eval₂_X,MvPolynomial.eval₂_rename,sub_eq_zero,recover_expand] at hi
  exact hi rfl

end RigidData

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
