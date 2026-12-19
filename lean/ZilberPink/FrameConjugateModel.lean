import ZilberPink.ArithmeticFrameMonomials
import ZilberPink.ArithmeticFrameRatio

namespace ZilberPink.FrameConjugate

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover ArithmeticFrame
variable {P Q : Finset ℂ} {n : ℕ} {M : Model P n} {N : Model Q n} {σ : ℂ ≃+* ℂ}

def onConstants (σ : ℂ ≃+* ℂ) : K →+* K where
  toFun x := ⟨σ x, mem_algebraicClosure_iff.mpr (IsAlgebraic.algHom σ.toRingHom.toRatAlgHom
    (mem_algebraicClosure_iff.mp x.property))⟩
  map_zero' := Subtype.ext (map_zero σ)
  map_one' := Subtype.ext (map_one σ)
  map_add' _ _ := Subtype.ext (map_add σ _ _)
  map_mul' _ _ := Subtype.ext (map_mul σ _ _)

@[simp] theorem onConstants_apply (σ : ℂ ≃+* ℂ) (a : K) : inc (onConstants σ a) = σ (inc a) := rfl

variable (c : M.Conjugate σ N)

def scalar (f : M.Ω → ℂ) : N.Ω → ℂ := σ ∘ f ∘ c.symm.map

@[simp] theorem scalar_map (f : M.Ω → ℂ) (x : M.Ω) : scalar c f (c.map x) = σ (f x) := by
  simp [scalar]

include c in
theorem arithmetic (h : M.IsArithmetic) : N.IsArithmetic := by
  intro τ y
  let v : ArithmeticAut := {
    toRingEquiv := (σ.trans τ.toRingEquiv).trans σ.symm
    commutes' := fun a => by
      change σ.symm (τ (σ (inc a))) = inc a
      rw [← onConstants_apply,τ.commutes,onConstants_apply,σ.symm_apply_apply] }
  obtain ⟨x,hx⟩ := h v (c.symm.map y)
  refine ⟨c.map x,?_⟩
  rw [c.pos,hx,c.symm.pos]
  funext i
  change σ (σ.symm (τ (σ (σ.symm _)))) = _
  simp

theorem evaluate (p : MvPolynomial (Fin (n+1)) K) (x : M.Ω) :
    ev N (c.map x) (p.map (onConstants σ)) = σ (ev M x p) := by
  have he : (ev N (c.map x)).comp (MvPolynomial.map (onConstants σ)) = σ.toRingHom.comp (ev M x) := by
    ext <;> simp [ev,c.pos,onConstants]
  exact DFunLike.congr_fun he p

theorem regular {f : M.Ω → ℂ} (hf : Regular M f) : Regular N (scalar c f) := by
  intro y
  obtain ⟨p,q,hq,he⟩ := hf (c.symm.map y)
  refine ⟨p.map (onConstants σ),q.map (onConstants σ),?_,fun z => ?_⟩
  · rw [← c.map_symm y,evaluate]
    exact (map_ne_zero σ).mpr hq
  rw [← c.map_symm z,evaluate,evaluate,scalar_map,he,map_mul]

def deck {G : Type} [Group G] (D : Deck M G) : Deck N G where
  arrow g := (D.arrow g).conjugate c c
  one x := by rw [← c.map_symm x,Arrow.conjugate_map,D.one]
  mul g h x := by rw [← c.map_symm x,Arrow.conjugate_map,Arrow.conjugate_map,Arrow.conjugate_map,D.mul]
  free g x he := by
    rw [← c.map_symm x,Arrow.conjugate_map] at he
    exact D.free g _ (c.equiv.injective he)
  transitive x y he := by
    have hp : M.π (c.symm.map x) = M.π (c.symm.map y) := by
      apply Subtype.ext
      rw [c.symm.proj,c.symm.proj,he]
    obtain ⟨g,hg⟩ := D.transitive _ _ hp
    exact ⟨g,by rw [← c.map_symm x,Arrow.conjugate_map,hg,c.map_symm]⟩

end
end ZilberPink.FrameConjugate
