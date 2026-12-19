import ZilberPink.CuspTensorPencil
import ZilberPink.MOTransport

/-! # Tensoring the transported pencil -/

namespace ZilberPink.Coordinates

open Matrix JointCusp Twist
open scoped Topology

variable {r d k : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {T : Fin k → Mat r}

theorem JointCusp.Pencils.tensor (h : Pencils w a Q H T) (p q : ℕ) :
    Pencils 0 (tag p q w a) (liftRep p q w Q) (rep p q w ∘ H) (rep p q w ∘ T) := by
  refine ⟨?_,?_,?_,fun i => rep_isometry p q w (h.isometry i)⟩
  · intro x hx
    have hm := h.marked x hx
    refine ⟨Twist.polarized p q hm.1 (map_liftRep p q w (algebraMap ℚ ℂ) Q),?_⟩
    intro e u hu h₀
    obtain ⟨S,hS⟩ := hm.2 u hu h₀
    have he := hu.continuousAt.eventually (isOpen_region.mem_nhds (h₀.symm ▸ hx))
    exact ⟨_,horizontalFrame p q w hS (he.mono fun _ hy => (h.marked _ hy).1.basis)⟩
  · intro x hx i
    simp only [Function.comp_apply,h.shift _ hx,rep_mul]
  intro i
  simp only [Function.comp_apply,← rep_conj,h.real]

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {f : Vec k × Vec d → X} (P : V.PowerCusp f)

theorem tensor_transportedFrame (V : Variation M r) (p q : ℕ) {x b : X} (γ : Path (M.point x) (M.point b)) :
    ((V.tensorVariation p q).transportedFrame γ).val = rep p q V.weight (V.transportedFrame γ).val := by
  change _ * rep p q V.weight (V.H x x) = rep p q V.weight ((V.transportChange γ).l * V.H x x)
  rw [tensor_transport,rep_mul]

theorem PowerCusp.exists_tensor (hk : 0 < k) (p q : ℕ) :
    ∃ (R : (V.tensorVariation p q).PowerCusp f) (l : ℕ), 0 < l ∧ R.center = P.center ∧
      R.m = (fun i => l * P.m i) ∧ R.H = fun x => rep p q V.weight (P.H (scale (fun _ => l) x.1,x.2)) := by
  apply (V.tensorVariation p q).powerCusp_of_pencil hk P.positive (P.pencils.tensor p q)
  intro x hx
  obtain ⟨γ,hγ⟩ := P.transport x hx
  exact ⟨γ,(V.tensor_transportedFrame p q γ).trans (congrArg _ hγ)⟩

end Variation
end ZilberPink.Coordinates
