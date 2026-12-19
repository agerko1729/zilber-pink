import ZilberPink.PacketCurveFiber
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The embedding mass of prescribed full tuples
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve

open Separation Coordinates Polynomial
noncomputable section
open scoped NumberField
open CycloSpecialization (atValue)

variable {n : ℕ} {E F J : CoeffField} [NumberField J] [NumberField F]

def packet (E F : CoeffField) (z : ℂ) (x : Vec n) (S : Finset ℂ) (y : ℂ → Vec n) : Set (F →+* ℂ) :=
  {σ | ∃ t ∈ S, ∀ a : F, ((a:ℂ) ∈ E → σ a = a) ∧
    ((a:ℂ) = z → σ a = t) ∧ ∀ i, (a:ℂ) = x i → σ a = y t i}

theorem packet_mass (he : E ≤ J) (hf : J ≤ F) {z : ℂ} {x : Vec n} (hz : z ∈ J) (hx : ∀ i, x i ∈ J)
    {S : Finset ℂ} {y : ℂ → Vec n} (h : ∀ t ∈ S, Related E z x t (y t)) :
    (S.card:ℝ) ≤ Module.finrank ℚ J * mass (packet E F z x S y) := by
  let T := fun t : S => {σ : F →+* ℂ | ∀ a : F, ((a:ℂ) ∈ E → σ a = a) ∧
    ((a:ℂ) = z → σ a = t.val) ∧ ∀ i, (a:ℂ) = x i → σ a = y t.val i}
  have hd : Pairwise (fun t v => Disjoint (T t) (T v)) := by
    intro t v hv
    refine Set.disjoint_left.mpr fun σ hs hs' => ?_
    let a : F := ⟨z,hf hz⟩
    exact hv (Subtype.ext (((hs a).2.1 rfl).symm.trans ((hs' a).2.1 rfl)))
  have hk (t : S) : 1 ≤ Module.finrank ℚ J * mass (T t) := by
    obtain ⟨τ,hτ,hz',hx'⟩ := h t.val t.property
    apply one_le_mass hf (τ.toRingHom.comp (algebraMap J ℂ))
    intro σ hs a
    have H (b : ℂ) (hb : b ∈ J) (ha : (a:ℂ) = b) : σ a = τ b := by
      let v : J := ⟨b,hb⟩
      rw [show a = IntermediateField.inclusion hf v from Subtype.ext ha]
      exact DFunLike.congr_fun hs v
    exact ⟨fun ha => (H a (he ha) rfl).trans (hτ ⟨a,ha⟩),
      fun ha => (H _ hz ha).trans hz',fun i ha => (H _ (hx i) ha).trans (congrFun hx' i)⟩
  calc
    _ = ∑ _ : S, (1:ℝ) := by simp
    _ ≤ ∑ t, Module.finrank ℚ J * mass (T t) := Finset.sum_le_sum fun t _ => hk t
    _ = _ := by
      rw [show packet E F z x S y = ⋃ t, T t by ext; simp [packet,T],← Finset.mul_sum]
      simp only [mass,← Finset.sum_div,Set.ncard_iUnion_of_finite (fun t => Set.toFinite (T t)) hd,
        finsum_eq_sum_of_fintype,Nat.cast_sum]

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve
