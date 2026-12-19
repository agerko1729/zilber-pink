import ZilberPink.PacketCurveDegree
import ZilberPink.PacketCurvePresentation

/-!
# The full tuple estimate with the number of conjugate lifts
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve

open Separation Coordinates Polynomial
noncomputable section
open scoped NumberField
open CycloSpecialization (atValue)

variable {E : CoeffField} {n m N b : ℕ} {S : Finset ℂ} {V : ℂ → Set (Vec n)}
    {z : ℂ} {x : Vec n} {H K : ℝ}

def OrbitBound (E : CoeffField) (z : ℂ) (x : Vec n) (b : ℕ) : Prop :=
  ∃ T : Finset (Vec n), T.card ≤ b ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a : E, σ (a:ℂ) = a) → σ z = z → σ ∘ x ∈ T

theorem Presentation.orbitBound (P : Presentation E V) (h : ConjugateSet E m N S) (hz : z ∈ S)
    (hx : x ∈ V z) (hN : avoidBound P.F ≤ N) : OrbitBound E z x (degreeBound P.F) := by
  have he (i : Fin n) : atValue (P.F i) z ≠ 0 := by
    have hp := avoids h hz (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (P.pos i)))
      ((Nat.lt_succ_of_le (Finset.le_sup (f:=fun i => (P.F i).leadingCoeff.natDegree) (Finset.mem_univ i))).trans_le hN)
    intro he
    apply hp
    have he' : (atValue (P.F i) z).coeff (P.F i).natDegree = 0 := by rw [he,coeff_zero]
    simpa [atValue,coeff_map,view,eval_map] using he'
  refine ⟨candidates P.F z,candidates_card _ _,fun σ hσ hz' => mem_candidates he (fun i => ?_)⟩
  simpa only [Function.comp_apply,hz'] using CycloSpecialization.aut_value σ hσ (P.roots z x hx i)

def Bounds (E : CoeffField) (z : ℂ) (x : Vec n) (S : Finset ℂ) (V : ℂ → Set (Vec n)) (b : ℕ) (H K : ℝ) : Prop :=
  ∃ (J : CoeffField) (_ : NumberField J), E ≤ J ∧ z ∈ J ∧ (∀ i, x i ∈ J) ∧
    ∀ (F : CoeffField) [NumberField F], J ≤ F → ∀ y : ℂ → Vec n, (∀ t ∈ S, y t ∈ V t) →
      0 < mass (packet E F z x S y) ∧ H ≤ b * K * mass (packet E F z x S y)

theorem bounds_of_degree (h : ConjugateSet E m N S) {J : CoeffField} [NumberField J]
    (hE : E ≤ J) (hz : z ∈ J) (hx : ∀ i, x i ∈ J)
    (ht : ∀ t ∈ S, ∀ y ∈ V t, Related E z x t y)
    (hH : 0 ≤ H) (hK : (Module.finrank ℚ J:ℝ)*H ≤ N*(b:ℝ)*K) : Bounds E z x S V b H K := by
  refine ⟨J,inferInstance,hE,hz,hx,fun F hF hJF y hy => ?_⟩
  let R := mass (packet E F z x S y)
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr h.pos
  have hR : (N:ℝ) ≤ Module.finrank ℚ J * R :=
    (Nat.cast_le.mpr h.count).trans (packet_mass hE hJF hz hx (fun t ht' => ht t ht' _ (hy t ht')))
  have hp : 0 < R := pos_of_mul_pos_right (hN.trans_le hR) (Nat.cast_nonneg _)
  refine ⟨hp,(mul_le_mul_iff_right₀ hN).mp ?_⟩
  calc
    _ ≤ (Module.finrank ℚ J:ℝ)*R*H := mul_le_mul_of_nonneg_right hR hH
    _ = (Module.finrank ℚ J:ℝ)*H*R := by ring
    _ ≤ ((N:ℝ)*b*K)*R := mul_le_mul_of_nonneg_right hK hp.le
    _ = _ := by ring

theorem bounds_of_orbit (h : ConjugateSet E m N S) (hz : z ∈ S) (hb : OrbitBound E z x b)
    (ht : ∀ t ∈ S, ∀ y ∈ V t, Related E z x t y)
    (hH : 0 ≤ H) (hK : (Module.finrank ℚ E:ℝ)*m*H ≤ K) : Bounds E z x S V b H K := by
  obtain ⟨T,hb,ho⟩ := hb
  obtain ⟨D,hD,hE,hz',hd⟩ := h.field z hz
  letI := hD
  obtain ⟨J,hJ,hDJ,hx,hd'⟩ := field_of_orbit (E:=D) (fun σ hσ =>
    ho σ (fun a => hσ ⟨a.val,hE a.property⟩) (hσ ⟨z,hz'⟩))
  letI := hJ
  have he := hd'.trans (Nat.mul_le_mul hd hb)
  refine bounds_of_degree h (hE.trans hDJ) (hDJ hz') hx ht hH ?_
  calc
    _ ≤ ((Module.finrank ℚ E:ℝ)*m*N*b)*H := mul_le_mul_of_nonneg_right (by exact_mod_cast he) hH
    _ = (N:ℝ)*b*((Module.finrank ℚ E:ℝ)*m*H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hK (by positivity)

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve
