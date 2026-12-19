import ZilberPink.PacketCurveTest
import ZilberPink.ClusterOrbit

/-!
# From simultaneous scalar tests to simultaneous transport of every coordinate
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve

open Separation Coordinates Polynomial
noncomputable section
open scoped NumberField
open CycloSpecialization (atValue)

variable {n : ℕ} {E : CoeffField} {m N : ℕ} {S : Finset ℂ} {z t : ℂ}

def Related (E : CoeffField) (z : ℂ) (x : Vec n) (t : ℂ) (y : Vec n) : Prop :=
  ∃ τ : ℂ ≃+* ℂ, (∀ a : E, τ (a:ℂ) = a) ∧ τ z = t ∧ τ ∘ x = y

def solves (F : Fin n → Polynomial (Polynomial E)) (z : ℂ) (x : Vec n) : Prop :=
  ∀ i, (atValue (F i) z).eval (x i) = 0

def candidates (F : Fin n → Polynomial (Polynomial E)) (z : ℂ) : Finset (Vec n) :=
  Fintype.piFinset fun i => (atValue (F i) z).roots.toFinset

def degreeBound (F : Fin n → Polynomial (Polynomial E)) : ℕ := ∏ i, (F i).natDegree

theorem candidates_card (F : Fin n → Polynomial (Polynomial E)) (z : ℂ) :
    (candidates F z).card ≤ degreeBound F := by
  unfold candidates degreeBound
  rw [Fintype.card_piFinset]
  exact Finset.prod_le_prod' fun i _ => (Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans natDegree_map_le)

theorem mem_candidates {F : Fin n → Polynomial (Polynomial E)} {x : Vec n}
    (hf : ∀ i, atValue (F i) z ≠ 0) (hx : solves F z x) : x ∈ candidates F z :=
  Fintype.mem_piFinset.mpr fun i => Multiset.mem_toFinset.mpr ((mem_roots (hf i)).mpr (hx i))

theorem related_of_tests (h : ConjugateSet E m N S) (hz : z ∈ S) (ht : t ∈ S)
    {F : Fin n → Polynomial (Polynomial E)} {x y : Vec n}
    (hf : ∀ i, atValue (F i) t ≠ 0) (hx : solves F z x)
    (he : ∀ b ≤ degreeBound F*n, ∃ G : Polynomial (Polynomial E),
      Transitive E t (atValue G t) ∧ (atValue G z).eval (test x b) = 0 ∧
        (atValue G t).eval (test y b) = 0) : Related E z x t y := by
  obtain ⟨τ,hτ,hzt⟩ := h.orbit z hz t ht
  obtain ⟨b,hb,hy⟩ := exists_test (candidates F t) y
  obtain ⟨G,hg,hgx,hgy⟩ := he b (hb.trans (Nat.mul_le_mul_right n (candidates_card F t)))
  have hv := CycloSpecialization.aut_value τ hτ hgx
  rw [hzt] at hv
  obtain ⟨ρ,hρ,hrt,hry⟩ := hg _ _ hv hgy
  let σ := τ.trans ρ
  have hs (a : E) : σ (a:ℂ) = a := by simp [σ,hτ,hρ]
  have hs' : σ z = t := by simp [σ,hzt,hrt]
  refine ⟨σ,hs,hs',hy _ (mem_candidates hf (fun i => ?_)) ?_⟩
  · simpa only [hs',Function.comp_apply] using CycloSpecialization.aut_value σ hs (hx i)
  rw [← test_aut]
  exact hry

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve
