import ZilberPink.ProjectPacketRadius
import ZilberPink.PacketCurveEstimates

/-!
# Embeddings and absolute heights under inversion
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

open Separation

theorem turn_aut (t x : ℂ) (σ : ℂ ≃+* ℂ) : σ (turn t x) = turn t (σ x) := by
  unfold turn
  split_ifs <;> simp

theorem turn_mem {J : CoeffField} {x : ℂ} (hx : x ∈ J) (t : ℂ) : turn t x ∈ J := by
  unfold turn
  split_ifs
  · exact hx
  exact J.inv_mem hx

theorem ConjugateSet.turn {E : CoeffField} {m N : ℕ} {S : Finset ℂ}
    (h : ConjugateSet E m N S) (t : ℂ) : ConjugateSet E m N (S.image (turn t)) := by
  refine ⟨h.pos,by rw [Finset.card_image_of_injective _ (turn_injective t)]; exact h.count,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨J,hJ,hE,hx',hd⟩ := h.field _ hx
    exact ⟨J,hJ,hE,turn_mem hx' t,hd⟩
  intro z hz u hu
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨σ,hσ,hxy⟩ := h.orbit _ hx _ hy
  exact ⟨σ,hσ,by rw [turn_aut,hxy]⟩

theorem turn_arithmeticCost {d h : ℕ} {z : ℂ} (hc : Locus.ArithmeticCost (fun _ : Fin 1 => z) d h)
    (t : ℂ) : Locus.ArithmeticCost (fun _ : Fin 1 => turn t z) d h := by
  by_cases ht : ‖t‖ ≤ 1
  · simpa only [turn,if_pos ht] using hc
  obtain ⟨J,hJ,hg,hz,hd,hc⟩ := hc
  refine ⟨J,hJ,hg,fun _ => turn_mem (hz 0) t,hd,fun H hH hJ v hv i => ?_⟩
  letI := hH
  have he : algebraMap H ℂ ∘ (fun k => (v k)⁻¹) = fun _ => z := by
    funext k
    have hk := congrFun hv k
    simp only [Function.comp_apply,turn,if_neg ht] at hk
    simp only [Function.comp_apply,map_inv₀,hk,inv_inv]
  simpa only [HeightLE,Height.logHeight₁_inv] using hc H hJ _ he i

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
