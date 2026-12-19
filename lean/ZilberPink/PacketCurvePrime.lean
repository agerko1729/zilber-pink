import ZilberPink.PacketCurvePresentation

/-!
# Irreducible algebraic covers of a line

Irreducibility here is over the chosen number
field. The criterion permits missing points
and arbitrary additional affine coordinates.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve

open Separation Coordinates Polynomial
noncomputable section
open scoped NumberField
open CycloSpecialization (atValue)

variable {n : ℕ} {E : CoeffField} {V : ℂ → Set (Vec n)}

def Vanishes (V : ℂ → Set (Vec n)) (p : MvPolynomial (Fin (n+1)) E) : Prop :=
  ∀ z, ∀ x ∈ V z, MvPolynomial.eval₂ (algebraMap E ℂ) (Fin.cons z x) p = 0

def PrimeOver (E : CoeffField) (V : ℂ → Set (Vec n)) : Prop :=
  (∃ z, (V z).Nonempty) ∧ ∀ p q : MvPolynomial (Fin (n+1)) E, Vanishes V (p*q) → Vanishes V p ∨ Vanishes V q

private def project (n : ℕ) (f : Polynomial E) : MvPolynomial (Fin (n+1)) E :=
  ∑ j ∈ Finset.range (f.natDegree+1), MvPolynomial.C (f.coeff j) * MvPolynomial.X 0 ^ j

private theorem project_eval (f : Polynomial E) (z : ℂ) (x : Vec n) :
    MvPolynomial.eval₂ (algebraMap E ℂ) (Fin.cons z x) (project n f) = (view f).eval z := by
  simp [project,view,eval_map,eval₂_eq_sum_range]

private theorem polynomial_test (F : Fin n → Polynomial (Polynomial E)) (b : ℕ) (G : Polynomial (Polynomial E)) :
    ∃ p : MvPolynomial (Fin (n+1)) E, ∀ z x,
      MvPolynomial.eval₂ (algebraMap E ℂ) (Fin.cons z x) p = (atValue G z).eval (test (scaled F z x) b) := by
  let q := ∑ i : Fin n, project n (F i).leadingCoeff * MvPolynomial.X i.succ * MvPolynomial.C (b:E)^i.val
  have he (z : ℂ) (x : Vec n) : MvPolynomial.eval₂ (algebraMap E ℂ) (Fin.cons z x) q = test (scaled F z x) b := by
    simp [q,test,scaled,project_eval]
  let p := ∑ j ∈ Finset.range (G.natDegree+1), project n (G.coeff j) * q ^ j
  refine ⟨p,fun z x => ?_⟩
  simp only [p,MvPolynomial.eval₂_sum,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_pow,project_eval,he]
  rw [atValue,eval_map,eval₂_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [view,eval_map]; rfl

theorem PrimeOver.presentation (hp : PrimeOver E V)
    {F : Fin n → Polynomial (Polynomial E)} (hd : ∀ i, 0 < (F i).natDegree)
    (hr : ∀ z, ∀ x ∈ V z, solves F z x) : Nonempty (Presentation E V) := by
  refine ⟨⟨F,hd,hr,fun b => ?_⟩⟩
  let R := fun G : Polynomial (Polynomial E) =>
    ∀ z, ∀ x ∈ V z, (atValue G z).eval (test (scaled F z x) b) = 0
  change ∃ G, CycloSpecialization.Cover G ∧ R G
  apply exists_irreducible_monic
  · obtain ⟨z,x,hx⟩ := hp.1
    intro h
    simpa [atValue] using h z x hx
  · intro G H h
    obtain ⟨p,he⟩ := polynomial_test F b G
    obtain ⟨q,hq⟩ := polynomial_test F b H
    have hf : Vanishes V (p*q) := by
      intro z x hx
      rw [MvPolynomial.eval₂_mul,he,hq]
      simpa only [atValue,Polynomial.map_mul,eval_mul] using h z x hx
    rcases hp.2 p q hf with hf|hf
    · exact Or.inl (fun z x hx => (he z x).symm.trans (hf z x hx))
    exact Or.inr (fun z x hx => (hq z x).symm.trans (hf z x hx))
  let I := Σ z, V z
  let v := fun s : I => scaled F s.1 s.2.val
  have h (i) : ∃ G : Polynomial (Polynomial E), G.Monic ∧ ∀ s : I, (atValue G s.1).eval (v s i) = 0 :=
    ⟨normalize F i,monic_normalize hd i,fun s => solves_scaled hd (hr _ _ s.2.property) i⟩
  obtain ⟨G,hg,he⟩ := monic_test h b
  exact ⟨G,hg,fun z x hx => he ⟨z,x,hx⟩⟩

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve
