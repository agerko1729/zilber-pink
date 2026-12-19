import ZilberPink.LevelReturnEquivariance

/-!
# Embeddings of a common data field transport the entire level fiber
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Function Module Filter RiemannCover Trace GaloisPacket
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
open LevelReturn Separation SheetReturns
namespace KernelAt
variable {hG hx} {H : Type} [Group H] {ρ : M.LoopCompletion x →* H} (A : hG.KernelAt hx ρ)

theorem transport_deck {K : CoeffField} (hk : A.field ≤ K)
    (σ : K →+* ℂ) (hs : σ.comp (IntermediateField.inclusion hk).toRingHom = algebraMap A.field ℂ)
    (g : ρ.range) (z w : A.L.N.Ω) (u v : Fin (A.L.d+n+1) → K)
    (he : algebraMap K ℂ ∘ u = A.L.A.joint.pos z) (hw : σ ∘ u = A.L.A.joint.pos w)
    (hg : algebraMap K ℂ ∘ v = A.L.A.joint.pos ((A.L.deck A.realizes g).map z)) :
    σ ∘ v = A.L.A.joint.pos ((A.L.deck A.realizes g).map w) := by
  let B := A.L.deck A.realizes g
  have hh (i : Fin (A.L.d+A.L.d+1)) : B.joint.pos z i ∈ K := by
    rcases Arrow.indices i with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · rw [B.input_at,← A.L.A.input_at,← he]
      exact (u _).property
    rw [B.output_at,← A.L.A.input_at,← hg]
    exact (v _).property
  let p := fun i => (⟨B.joint.pos z i,hh i⟩ : K)
  have h₁ (i) : p (Arrow.input _ _ i) = u (Arrow.input _ _ i) := Subtype.ext
    ((B.input_at z i).trans ((A.L.A.input_at z i).symm.trans (congrFun he.symm _)))
  have h₂ (i) : p (Arrow.output _ _ i) = v (Arrow.input _ _ i) := Subtype.ext
    ((B.output_at z i).trans ((A.L.A.input_at _ i).symm.trans (congrFun hg.symm _)))
  have hB := (A.arithmetic_deck g).substitute (IntermediateField.inclusion hk).toRingHom
    (algebraMap K ℂ) σ rfl hs p (B.joint.pos_mem z)
  have hc : σ ∘ p = B.joint.pos w := B.realize_graph hB fun i =>
    (congrArg σ (h₁ i)).trans ((congrFun hw _).trans (A.L.A.input_at w i))
  funext j
  rcases Arrow.indices j with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact (congrArg σ (h₂ i).symm).trans ((congrFun hc _).trans
      ((B.output_at w i).trans (A.L.A.input_at _ i).symm))
  have hj : v (Arrow.output _ _ i) = u (Arrow.output _ _ i) := by
    apply Subtype.ext
    have he' := congrFun he (Arrow.output _ _ i)
    have hg' := congrFun hg (Arrow.output _ _ i)
    rw [A.L.A.output_at,A.L.deck_proj] at hg'
    rw [A.L.A.output_at] at he'
    exact hg'.trans he'.symm
  rw [comp_apply,hj,A.L.A.output_at,A.L.deck_proj]
  exact (congrFun hw _).trans (A.L.A.output_at w i)

end KernelAt
end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
