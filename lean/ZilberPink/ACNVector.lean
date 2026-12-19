import ZilberPink.ACNPullback

/-!
# Exact fixation of an integral tensor in the dyadic closure

Entrywise polynomial identities can be checked on integral
matrices before passage to the closure. This preserves the
vector itself in every format, including its sign.
-/

namespace ZilberPink.Coordinates

noncomputable section

open PrincipalLevel
variable {r : ℕ}

open Set Tensor

namespace Tensor

variable {m k : ℕ}

theorem tensorOver_continuous {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
    (i j : Word r m k) : Continuous (fun A : Matrix (Fin r) (Fin r) K => tensorOver m k A i j) := by
  unfold tensorOver
  apply continuous_finsetProd
  intro l _
  split_ifs
  · apply continuous_finsetProd
    intro t _
    generalize (i l).1 t = a
    generalize (j l).1 t = b
    cases a <;> cases b
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const

variable (v : Word r m k → ℤ)

def integralLift (K : Type) [CommRing K] : Word r m k → K := fun j => v j

theorem tensorOver_lift {K : Type} [CommRing K] (A : Matrix (Fin r) (Fin r) ℤ) :
    (tensorOver m k (cast K A)).mulVec (integralLift v K) = integralLift ((tensorOver m k A).mulVec v) K := by
  rw [← tensorOver_cast]
  exact funext fun j => ((Int.castRingHom K).map_mulVec (tensorOver m k A) v j).symm

theorem fixed_in_closure {S : Set (Matrix (Fin r) (Fin r) ℤ)}
    (hf : ∀ A ∈ S, (rho m k (cast ℂ A)).mulVec (integralLift v ℂ) = integralLift v ℂ)
    {T : Matrix (Fin r) (Fin r) ℤ_[2]} (hT : T ∈ closure (cast ℤ_[2] '' S)) :
    (tensorOver m k T).mulVec (integralLift v ℤ_[2]) = integralLift v ℤ_[2] := by
  let f := fun A : Matrix (Fin r) (Fin r) ℤ_[2] => (tensorOver m k A).mulVec (integralLift v ℤ_[2])
  have hh : Continuous f := continuous_pi fun i =>
    continuous_finsetSum _ fun j _ => (tensorOver_continuous i j).mul continuous_const
  have he : IsClosed {A | f A = integralLift v ℤ_[2]} := isClosed_eq hh continuous_const
  apply closure_minimal _ he hT
  rintro _ ⟨A,hA,rfl⟩
  have ht := hf A hA
  rw [← tensorOver_complex,tensorOver_lift] at ht
  have hu : (tensorOver m k A).mulVec v = v := funext fun i => Int.cast_injective (congrFun ht i)
  change (tensorOver m k (cast ℤ_[2] A)).mulVec (integralLift v ℤ_[2]) = _
  rw [tensorOver_lift,hu]

end Tensor

end

end ZilberPink.Coordinates

namespace ZilberPink.Coordinates.Variation.GenericMark

open PrincipalLevel Tensor Set
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {Z : Subvariety X} (s : V.GenericMark z Z)
    {Γ : Type} [Group Γ] {τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2]} {Δ : Subgroup Γ} {d : ℕ}

variable {Y : Type} [TopologicalSpace Y] [IrreducibleSpace Y] {m : ℕ} {N : ProjectiveModel Y m}
    {f : Y → X} (hf : N.RegularInCharts M f) (hs : N.Smooth) (hZ : ∀ y, f y ∈ (Z : Set X))
    {v : Y} (hv : f v = s.x)

include hs hZ hv

theorem fixed_dyadic_pullback (hd : d = 3 ∨ d = 4) (hc : s.InLoopClosure ((V.pullback hf).monodromyGroup v) d τ Δ)
    {t k : ℕ} {p : ℤ} (u : Word r t k → ℤ) (hu : integralLift u ℂ ∈ hodgeVectors V.weight V.label s.frame t k p)
    {g : Γ} (hg : g ∈ Δ) :
    (tensorOver t k (τ g)).mulVec (integralLift u ℤ_[2]) = integralLift u ℤ_[2] := by
  refine fixed_in_closure u ?_ (hc g hg)
  rintro A ⟨hl,e,he,hA⟩
  by_cases hn : integralLift u ℂ = 0
  · rw [hn,Matrix.mulVec_zero]
  let G : Set (Mat r) := {T | T.det ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧
    (rho t k T).mulVec (integralLift u ℂ) = c • integralLift u ℂ}
  let D : LineDetector G := ⟨t,k,integralLift u ℂ,hu.1,hn,fun _ => Iff.rfl⟩
  rw [hA]
  exact s.fixed_hodge_line_pullback hf hs hZ hv he hd (s.principal_of_matrix hl hA) D ⟨p,hu⟩

end
end ZilberPink.Coordinates.Variation.GenericMark
