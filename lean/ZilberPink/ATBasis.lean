import ZilberPink.Arithmetic

/-!
# Transporting an invariant trace action to fixed coordinates

A section and a retraction identify a given vector space
with the tangent at the identity in the span algebra.
-/

namespace ZilberPink.Arithmetic.TraceData

open Set

variable {K Γ A U : Type*} [Field K] [Group Γ] {N : Subgroup Γ} [N.Normal]
    [Ring A] [Algebra K A] (D : TraceData K N A)

structure TangentFrame (U : Type*) [AddCommGroup U] [Module K U] where
  embed : U →ₗ[K] A
  back : A →ₗ[K] U
  left : Function.LeftInverse back embed
  tangent : ∀ x, x ∈ embed.range ↔ Tangent K (range D.ρ) x

namespace TangentFrame

variable {D} [AddCommGroup U] [Module K U] (E : D.TangentFrame U)

theorem stable (g : Γ) {x : A} (hx : x ∈ E.embed.range) : D.action g x ∈ E.embed.range :=
  (E.tangent _).mpr (D.tangent_stable g ((E.tangent _).mp hx))

theorem project {x : A} (hx : x ∈ E.embed.range) : E.embed (E.back x) = x := by
  obtain ⟨u, rfl⟩ := hx
  rw [E.left]

noncomputable def extension : Γ →* Module.End K U where
  toFun g := E.back.comp ((D.action g).comp E.embed)
  map_one' := by
    apply LinearMap.ext
    intro x
    rw [map_one D.action]
    exact E.left x
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change E.back (D.action (g * h) (E.embed x)) =
      E.back (D.action g (E.embed (E.back (D.action h (E.embed x)))))
    rw [E.project (E.stable h ⟨x, rfl⟩), map_mul D.action]
    rfl

theorem embed_extension (g : Γ) (x : U) : E.embed (E.extension g x) = D.action g (E.embed x) :=
  E.project (E.stable g ⟨x, rfl⟩)

theorem inner (n : N) (x : U) : E.embed (E.extension (n : Γ) x) = D.ρ n * E.embed x * D.ρ n⁻¹ :=
  (E.embed_extension _ _).trans (D.action_inner n _)

theorem bracket (g : Γ) {x y z : U} (h : E.embed z = E.embed x * E.embed y - E.embed y * E.embed x) :
    E.embed (E.extension g z) =
      E.embed (E.extension g x) * E.embed (E.extension g y) - E.embed (E.extension g y) * E.embed (E.extension g x) := by
  simp only [E.embed_extension, h, map_sub, D.action_mul]

theorem continuous_extension [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [TopologicalSpace A] [ContinuousAdd A] [ContinuousConstSMul K A] [TopologicalSpace U]
    (hc : Continuous D.ρ) (h : Continuous E.back) (x : U) : Continuous (fun g => E.extension g x) :=
  h.comp (D.action_continuous hc (E.embed x))

end TangentFrame
end ZilberPink.Arithmetic.TraceData
