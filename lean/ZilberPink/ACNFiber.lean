import ZilberPink.ACNModel
import ZilberPink.ACNDyadic
import ZilberPink.ACGFiber

/-!
# Building the fiber test from principal geometric containment

The two arithmetic implications concern only the indicated
tensor formats. A generic regular point yields an anchor
with contained point group by density of algebraic points.
-/

namespace ZilberPink.Coordinates.Variation.GenericMark

open PrincipalLevel Tensor Set
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {Z : Subvariety X} (s : V.GenericMark z Z)
    {Γ : Type} [Group Γ] {τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2]} {Δ : Subgroup Γ} {d : ℕ}

def NearbyFiberTests (τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2]) (Δ : Subgroup Γ) (k : ℕ) : Prop :=
  M.Near s.x (fun y => y ∈ (Z : Set X) → M.AlgebraicPoint y →
    (∃ K : Subgroup Γ, Δ ⊔ K = ⊤ ∧ ∀ (G : Set (Mat r)) (D : LineDetector G),
      D.m = V.testFormat.1 → D.k ≤ 3*V.testFormat.2 → D.IsHodge V.weight V.label (s.frameAt y) →
        D.IsStable (τ.comp K.subtype)) ∧
    (∃ H : Subgroup Γ, ∀ (G : Set (Mat r)) (D : LineDetector G),
      D.m = k → D.k ≤ Fintype.card (Slot r k × Slot r k) → D.IsStable (τ.comp H.subtype) →
        D.IsHodge V.weight V.label (s.frameAt y)))

variable {k a : ℕ}

theorem fiberTests_of_nearby (hM : M.StableOverAlgebraics) (hZ : Chow.DefinedOverAlgebraics M.chow (Z : Set X))
    (L : M.LocalPlot (Z : Set X) s.x a) (hf : s.NearbyFiberTests τ Δ k)
    (hΔ : ∀ g ∈ Δ, (τ g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ RationalLocus.points ℚ_[2] s.group) :
    s.FiberTests τ k := by
  have hn := (V.near_markedGroup_of_max L (V.covers s.x) s.generic).and hf
  obtain ⟨j,hj,U,hU,hnear⟩ := hn
  obtain ⟨y,hy,hyj,hyU,hya⟩ := hM.exists_algebraicPoint_in_chart hZ s.mem hj hU
  obtain ⟨hh,hf'⟩ := hnear y hyj hyU
  obtain ⟨K,hK,hke⟩ := (hf' hy hya).1
  refine ⟨a,L,Δ,K,y,hy,hya,(hh hy).1,(hh hy).2,hK,hΔ,hke,?_⟩
  exact ⟨j,hj,U,hU,fun x hx hu he ha => ⟨((hnear x hx hu).1 he).1,((hnear x hx hu).2 he ha).2⟩⟩

theorem fiberTests_of_relative (hM : M.StableOverAlgebraics) (hZ : Chow.DefinedOverAlgebraics M.chow (Z : Set X))
    (L : M.LocalPlot (Z : Set X) s.x a) (hf : s.NearbyFiberTests τ Δ k)
    (hd : d = 3 ∨ d = 4) (hc : s.InLoopClosure s.relativeLoops d τ Δ) : s.FiberTests τ k :=
  s.fiberTests_of_nearby hM hZ L hf (s.geometric_of_relative hd hc)

variable {Y : Type} [TopologicalSpace Y] [IrreducibleSpace Y] {m : ℕ} {N : ProjectiveModel Y m}
    {f : Y → X} (hf : N.RegularInCharts M f) (hs : N.Smooth) (hZ : ∀ y, f y ∈ (Z : Set X))
    {v : Y} (hv : f v = s.x)

include hs hZ hv

theorem geometric_of_levelFour_pullback
    (hg : ∀ g ∈ Δ, τ g ∈ closure (cast ℤ_[2] '' s.loopMatrices ((V.pullback hf).monodromyGroup v)))
    (hl : Δ ≤ levelFour τ) :
    ∀ g ∈ Δ, (τ g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ RationalLocus.points ℚ_[2] s.group :=
  s.geometric_of_pullback hf hs hZ hv (Or.inr rfl) (s.inLoopClosure_of_levelFour hg hl)

theorem fiberTests_of_pullback (hM : M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics M.chow (Z : Set X))
    (L : M.LocalPlot (Z : Set X) s.x a) (ht : s.NearbyFiberTests τ Δ k)
    (hd : d = 3 ∨ d = 4) (hc : s.InLoopClosure ((V.pullback hf).monodromyGroup v) d τ Δ) : s.FiberTests τ k :=
  s.fiberTests_of_nearby hM hA L ht (s.geometric_of_pullback hf hs hZ hv hd hc)

end
end ZilberPink.Coordinates.Variation.GenericMark
