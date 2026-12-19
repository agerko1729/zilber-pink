import ZilberPink.LocalPacketOrbit
import ZilberPink.ConstantPacketMass

/-!
# Embedding mass in a transitive algebraic fiber

Once a separable fiber is defined over the
projection field, its degree gives the only
further cost here.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket

open Polynomial
noncomputable section
open scoped NumberField

open Separation

def PacketBound (E : CoeffField) (z : ℂ) (H K : ℝ) (p : Polynomial ℂ) : Prop :=
  ∃ S : Finset ℂ, S.Nonempty ∧ S.card = p.natDegree ∧ (∀ y, y ∈ S ↔ p.eval y = 0) ∧
    ∀ x ∈ S, ∃ (J : CoeffField) (_ : NumberField J), E ≤ J ∧ Complex.I ∈ J ∧ z ∈ J ∧ x ∈ J ∧
      ∀ (F : CoeffField) [NumberField F], J ≤ F → ∀ y ∈ S,
        0 < mass (constantPacket E F z x y) ∧ H ≤ p.natDegree * K * mass (constantPacket E F z x y)

def Transitive (E : CoeffField) (z : ℂ) (p : Polynomial ℂ) : Prop :=
  ∀ x y, p.eval x = 0 → p.eval y = 0 → ∃ τ : ℂ ≃+* ℂ, (∀ a : E, τ (a:ℂ) = a) ∧ τ z = z ∧ τ x = y

theorem packetBound_of_transitive {E J : CoeffField} [NumberField J] (hi : Complex.I ∈ E) (h : E ≤ J)
    {z : ℂ} (hz : z ∈ J) {p : Polynomial J} (hm : p.Monic) (hd : 0 < (view p).natDegree)
    (hs : (view p).Separable) (ht : Transitive E z (view p)) {H K : ℝ} (hH : 0 ≤ H)
    (hK : (Module.finrank ℚ J:ℝ)*H ≤ K) : PacketBound E z H K (view p) := by
  let S : Finset ℂ := ⟨(view p).roots,nodup_roots hs⟩
  have hc : S.card = (view p).natDegree := (IsAlgClosed.splits (view p)).natDegree_eq_card_roots.symm
  have he (x : ℂ) : x ∈ S ↔ (view p).eval x = 0 := mem_roots (hm.map _).ne_zero
  refine ⟨S,Finset.card_pos.mp (hc.symm ▸ hd),hc,he,?_⟩
  intro x hx
  obtain ⟨T,hT,hj,hx',hr⟩ := Energy.Characters.Equation.field_of_root hm (by rw [← eval_map]; exact (he x).mp hx)
  letI := hT
  have hb := h.trans hj
  refine ⟨T,hT,hb,hb hi,hj hz,hx',?_⟩
  intro F hF htf y hy
  obtain ⟨τ,h₃,h₁,h₂⟩ := ht x y ((he x).mp hx) ((he y).mp hy)
  let M := mass (constantPacket E F z x y)
  have hh : 1 ≤ (Module.finrank ℚ T:ℝ) * M := transport_mass (hb hi) (hj hz) hx' htf hb (h₃ ⟨_,hi⟩) h₁ h₂ h₃
  have hm' : 0 < M := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) (Module.finrank ℚ T)) hn]
  have ha : (Module.finrank ℚ T:ℝ) ≤ (Module.finrank ℚ J:ℝ)*(view p).natDegree := by
    rw [view,hm.natDegree_map]
    exact_mod_cast hr
  have hc := hh.trans (mul_le_mul_of_nonneg_right ha hm'.le)
  refine ⟨hm',?_⟩
  calc
    _ ≤ H*((Module.finrank ℚ J:ℝ)*(view p).natDegree*M) := le_mul_of_one_le_right hH hc
    _ = ((view p).natDegree:ℝ)*((Module.finrank ℚ J:ℝ)*H)*M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _)) hm'.le

end
end ZilberPink.Precision.LineApprox.LocalPacket
