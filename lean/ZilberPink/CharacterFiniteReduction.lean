import ZilberPink.CharacterProjected
import ZilberPink.CharacterTraceRing

/-!
# Finiteness at fixed precision without a degree estimate
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Hermitian Cut
variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B] {P : Finset ℂ}
    {q : ℕ} (D : Family B q) {A : Type} (b : (D.sheets A).Total)
    (π : B → punctured P) (hc : IsCoveringMap π)

namespace Family

variable {K : Type} [CommRing K] [Finite K] {r : ℕ} (c : (D.sheets K).Total)

omit [LocPathConnectedSpace B] in
theorem finite_reached (hq : 0 < q) (hr : TraceOver (D.X c.proj) r c.label) (x : B) :
    ((D.sheets K).reached c x).Finite := by
  let i : Fin q := ⟨0,hq⟩
  have hn : (D.X x).P.Nonempty := ⟨D.sites x i,show D.sites x i ∈ ((D.X x).P : Set ℂ) by
    rw [← D.cover]
    exact mem_range_self i⟩
  refine (finite_traces (K := K) (r := r) hn).subset fun s hs => ?_
  have h : (D.sheets K).Invariant (fun x => {χ | TraceOver (D.X x) r χ}) :=
    fun x y hy χ => TraceOver.transfer_iff ((D.chart x).e y hy).loops χ
  exact h.propagate _ c ⟨x,s⟩ hr hs

theorem finite_fiber (hq : 0 < q) (hr : TraceOver (D.X c.proj) r c.label)
    (hp : (π ⁻¹' {π c.proj}).Finite) : (D.fiber c π).Finite := by
  let T := fun x => range (fun y : (D.sheets K).reached c x => (⟨x,y⟩ : (D.system c).Total))
  have ht (x) : (T x).Finite := by
    letI := (D.finite_reached c hq hr x).to_subtype
    exact finite_range _
  refine (hp.biUnion fun x _ => ht x).subset ?_
  exact fun u hu => mem_iUnion₂.mpr ⟨u.proj,hu,u.label,rfl⟩

theorem finite_reduced (b₀ : (D.sheets ℤ).Total) (m : ℕ) (hq : 0 < q)
    (hr : TraceOver (D.X b₀.proj) r b₀.label) (hp : (π ⁻¹' {π b₀.proj}).Finite) :
    (D.fiber (D.reduced m b₀) π).Finite :=
  D.finite_fiber π (D.reduced m b₀) hq (hr.map (Int.castRingHom (ZMod (2^m)))) hp

end Family

end
end ZilberPink.Energy.Characters
