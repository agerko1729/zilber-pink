import ZilberPink.ReferenceLattice
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Loop matrices on the fundamental group

Integral lattice transport gives a representation of
the fundamental group. A homeomorphism onto the
classical points recovers the entire monodromy image.
-/

namespace ZilberPink.Coordinates.Variation

open Set
open Path.Homotopic.Quotient

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x y : M.Points}

theorem transportChange_homotopic {γ δ : Path x y} (h : γ.Homotopic δ) :
    V.transportChange γ = V.transportChange δ :=
  congrArg RationalChange.ofLattice (V.latticeTransport_homotopic h)

noncomputable def piMatrices (x : M.Points) : FundamentalGroup M.Points x →* Mat r where
  toFun g := g.toPath.lift (fun γ => (V.transportChange γ).l)
    (fun _ _ h => congrArg RationalChange.l (V.transportChange_homotopic h))
  map_one' := V.transportChange_refl_l x
  map_mul' a b := by
    obtain ⟨γ,hγ⟩ := mk_surjective a.toPath
    obtain ⟨δ,hδ⟩ := mk_surjective b.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at hγ
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) = b at hδ
    subst a b
    exact congrArg RationalChange.l (V.transportChange_trans δ γ)

variable {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ M.Points) (z : Y)

noncomputable def loopMatrices : FundamentalGroup Y z →* Mat r :=
  (V.piMatrices (e z)).comp (FundamentalGroup.map ⟨e,e.continuous⟩ z)

theorem loopMatrices_path (γ : Path z z) :
    V.loopMatrices e z (.fromPath (Path.Homotopic.Quotient.mk γ)) = (V.transportChange (γ.map e.continuous)).l := rfl

theorem loopMatrices_range :
    range (V.loopMatrices e z) = RationalChange.l '' (V.monodromyGroup (M.value (e z)) : Set (RationalChange r)) := by
  ext A
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨γ,hγ⟩ := mk_surjective g.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
    rw [← hγ,V.loopMatrices_path]
    exact ⟨_,⟨_,rfl⟩,rfl⟩
  rintro ⟨_,⟨γ,rfl⟩,rfl⟩
  let δ := (γ.map e.symm.continuous).cast (e.symm_apply_apply z).symm (e.symm_apply_apply z).symm
  have hh : δ.map e.continuous = γ := by ext t; exact e.apply_symm_apply (γ t)
  exact ⟨.fromPath (Path.Homotopic.Quotient.mk δ),(V.loopMatrices_path e z δ).trans
    (congrArg (fun c : Path (e z) (e z) => (V.transportChange c).l) hh)⟩

theorem loopMatrices_finite_iff :
    (range (V.loopMatrices e z)).Finite ↔ (V.monodromyGroup (M.value (e z)) : Set (RationalChange r)).Finite := by
  rw [V.loopMatrices_range]
  exact ⟨fun h => h.of_finite_image fun _ _ _ _ he => RationalChange.eq_of_left_eq he,
    fun h => h.image _⟩

theorem loopMatrices_integral_trace :
    ∃ χ : FundamentalGroup Y z → ℤ, ∀ g, (V.loopMatrices e z g).trace = (χ g : ℂ) := by
  have h (g : FundamentalGroup Y z) : ∃ a : ℤ, (V.loopMatrices e z g).trace = (a : ℂ) := by
    obtain ⟨_,⟨γ,rfl⟩,he⟩ := (V.loopMatrices_range e z).subset (mem_range_self g)
    let A := LinearMap.toMatrix' (V.latticeTransport γ).toLinearMap
    refine ⟨A.trace,?_⟩
    rw [← he]
    change (∑ i, (A i i : ℂ)) = (↑(∑ i, A i i) : ℂ)
    rw [Int.cast_sum]
  choose χ he using h
  exact ⟨χ,he⟩

end ZilberPink.Coordinates.Variation
