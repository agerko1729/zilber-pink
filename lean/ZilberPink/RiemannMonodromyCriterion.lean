import ZilberPink.RiemannFieldModel
import ZilberPink.RiemannMonodromyModel
import ZilberPink.RiemannFieldFixed

/-!
# An iff criterion for descent of a pointed finite cover
-/

/-!
## Exact field of definition for a pointed kernel cover
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
variable {P : Finset ℂ} {z : punctured P} {H : Type} [Group H] [Finite H]
    [TopologicalSpace H] [DiscreteTopology H] (ρ : Completed z →* H)

variable (hP : ∀ a ∈ P, IsAlgebraic ℚ a) (hz : IsAlgebraic ℚ z.val) (E : IntermediateField ℚ Kbar)

def KernelStable : Prop :=
  ∀ g : galoisGroup z, g.val ∈ E.fixingSubgroup → ∀ a,
    ρ (galoisAction hP hz g a) = 1 ↔ ρ a = 1

omit [Finite H] [TopologicalSpace H] [DiscreteTopology H] in
theorem Realizes.fixed_iff {n : ℕ} {M : Model P n} {u : M.layer z} (h : Realizes ρ M u)
    (a : Completed z) : M.turn z a u = u ↔ ρ a = 1 := by
  simpa using h a 1

/-- The field controls equations over the punctured line and all the marked coordinates. -/
theorem exists_monodromy_over (he : E.fixingSubgroup ≤ galoisGroup z)
    (hc : Continuous ρ) (hs : KernelStable ρ hP hz E) :
    ∃ (d : ℕ) (N : Model P d) (v : N.layer z), PathConnectedSpace N.Ω ∧
      Realizes ρ N v ∧ Model.Defined E v ∧
      ∀ σ : baseAut z, σ.val ∈ fixingLifts z E → Model.PointedFixed v σ := by
  obtain ⟨n,M,u,h₁,h₂,hp,h⟩ := exists_monodromy_model ρ hP hc
  haveI := hp
  obtain ⟨d,F,hF⟩ := Model.exists_pointed h₁ h₂ u hz
  let N := Model.of F
  let v : N.layer z := u
  have hf (σ : baseAut z) (hσ : σ.val ∈ fixingLifts z E) : Model.PointedFixed v σ := by
    obtain ⟨_,g,hg,hg'⟩ := hσ
    let k : galoisGroup z := ⟨g,he hg⟩
    apply (hF σ).mpr
    intro a
    rw [← galoisAction_eq hP hz k σ hg',h.fixed_iff,h.fixed_iff]
    exact hs k hg a
  haveI : PathConnectedSpace N.Ω := hp
  exact ⟨d,N,v,hp,h,Model.defined_of_pointed E v hP hz he hf,hf⟩

end
end ZilberPink.RiemannCover

/-! ## The descent criterion -/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
variable {P : Finset ℂ} {z : punctured P} {H : Type} [Group H] [Finite H]
    [TopologicalSpace H] [DiscreteTopology H] (ρ : Completed z →* H)

variable (hP : ∀ a ∈ P, IsAlgebraic ℚ a) (hz : IsAlgebraic ℚ z.val) (E : IntermediateField ℚ Kbar)

theorem kernelStable_iff (he : E.fixingSubgroup ≤ galoisGroup z) (hc : Continuous ρ) :
    KernelStable ρ hP hz E ↔ ∃ (d : ℕ) (N : Model P d) (v : N.layer z),
      PathConnectedSpace N.Ω ∧ Realizes ρ N v ∧ Model.Defined E v := by
  constructor
  · intro hs
    obtain ⟨d,N,v,hp,h,hv,_⟩ := exists_monodromy_over ρ hP hz E he hc hs
    exact ⟨d,N,v,hp,h,hv⟩
  rintro ⟨d,N,v,_,h,hv⟩ g hg a
  let σ := extension g
  have hs := (hv.pointed σ ⟨σ.property,_,hg,extends_extension g⟩).mem
  rw [← h.fixed_iff,← h.fixed_iff,galoisAction_eq hP hz g σ (extends_extension g)]
  exact hs a

omit [Finite H] [TopologicalSpace H] [DiscreteTopology H] in
theorem Realizes.degree {n : ℕ} {M : Model P n} [PathConnectedSpace M.Ω] {u : M.layer z}
    (h : Realizes ρ M u) : Nat.card (M.layer z) = Nat.card ρ.range := by
  choose w hw using fun v : M.layer z => M.permutes_reaches z (u := u) (v := v)
    (PathConnectedSpace.joined _ _)
  let f (v : M.layer z) := Trace.eta _ (w v)
  have hf (v) : M.turn z (f v) u = v := by rw [show f v = _ from rfl,M.turn_eta,hw]
  let t (v : M.layer z) := ρ.rangeRestrict (f v)
  have hi : Injective t := by
    intro a b he
    have hm := (h (f a) (f b)).mpr (congrArg Subtype.val he)
    rwa [hf,hf] at hm
  have hs : Surjective t := by
    rintro ⟨_,a,rfl⟩
    let v := M.turn z a u
    exact ⟨v,Subtype.ext ((h _ _).mp (hf v))⟩
  exact Nat.card_congr (Equiv.ofBijective t ⟨hi,hs⟩)

end
end ZilberPink.RiemannCover
