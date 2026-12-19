import ZilberPink.KummerLifts
import ZilberPink.KummerMass

/-!
# Simultaneous embedding packets for all lifts

The field of any one lift supplies all packets
over the identity embedding of the Gaussian base
value. The estimate survives enlarging that field.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Separation

def Simultaneous (z : ℂ) (H K : ℝ) : Prop :=
  ∀ p : Polynomial ℤ, ramified p → ∃ S : Finset ℂ, S.Nonempty ∧ S.card = p.natDegree ∧
    (∀ y, y ∈ S ↔ (poly p).eval y = z) ∧
    ∀ x ∈ S, ∃ (E : CoeffField) (_ : NumberField E), Complex.I ∈ E ∧ z ∈ E ∧ x ∈ E ∧
      ∀ (F : CoeffField) [NumberField F], E ≤ F → ∀ y ∈ S,
        0 < mass (packets F z x y) ∧ H ≤ p.natDegree * K * mass (packets F z x y)

theorem simultaneous_of_perturbed {m : ℕ} {q : Polynomial ℤ} (hq : q.natDegree < m)
    (hc : (perturbed m q).eval 0 < 0) {z : ℂ} (hz : (poly (perturbed m q)).eval z = 0)
    {d h : ℕ} (hcost : Locus.ArithmeticCost (fun _ : Fin 1 => z) d h)
    {H K : ℝ} (hH : 0 ≤ H) (hK : d*H ≤ K) : Simultaneous z H K := by
  obtain ⟨J,hJ,hg,hj,hd,_⟩ := hcost
  letI := hJ
  intro p hp
  obtain ⟨S,hS,he⟩ := exists_lifts hq hp hz
  refine ⟨S,Finset.card_pos.mp (hS.symm ▸ hp.2.1),hS,he,?_⟩
  intro x hx
  obtain ⟨E,hE,hi,hx',hd'⟩ := field_of_lift hp J (hj 0) ((he x).mp hx)
  letI := hE
  have hI : Complex.I ∈ E := hi (hg (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)))
  have hz' : z ∈ E := hi (hj 0)
  refine ⟨E,hE,hI,hz',hx',?_⟩
  intro F hF hef y hy
  obtain ⟨τ,h₀,h₁,h₂⟩ := cover_fiber hq hc hp hz ((he x).mp hx) ((he y).mp hy)
  have hh := mass_of_transport hI hz' hx' hef h₀ h₁ h₂
  have hm : 0 < mass (packets F z x y) := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) (Module.finrank ℚ E)) hn]
  have ha : (Module.finrank ℚ E:ℝ) ≤ (d:ℝ)*p.natDegree := by
    exact_mod_cast hd'.trans (Nat.mul_le_mul_right _ hd)
  have hb : 1 ≤ (d:ℝ)*p.natDegree*mass (packets F z x y) := hh.trans (mul_le_mul_of_nonneg_right ha hm.le)
  refine ⟨hm,?_⟩
  calc
    _ ≤ H*((d:ℝ)*p.natDegree*mass (packets F z x y)) := le_mul_of_one_le_right hH hb
    _ = (p.natDegree:ℝ)*(d*H)*mass (packets F z x y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _)) hm.le

end
end ZilberPink.Precision.LineApprox
