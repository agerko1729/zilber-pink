import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Solvable

/-!
# Loops in a space with a continuous multiplication

Multiplying by a based loop gives a self-homotopy of the identity.
Naturality shows that the loop commutes with every loop class.
The multiplication need only have a two-sided identity.
-/

namespace ZilberPink.PathCover

open Set
open scoped unitInterval

variable {Y : Type*} [TopologicalSpace Y] {y : Y}

theorem loops_commute_of_mul (m : Y × Y → Y) (hc : Continuous m)
    (hl : ∀ a, m (y,a) = a) (hr : ∀ a, m (a,y) = a) (a b : FundamentalGroup Y y) :
    a * b = b * a := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  obtain ⟨δ,hδ⟩ := Path.Homotopic.Quotient.mk_surjective b.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at hγ
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) = b at hδ
  subst a b
  let F : (ContinuousMap.id Y).Homotopy (ContinuousMap.id Y) :=
    { toFun := fun p => m (γ p.1,p.2)
      continuous_toFun := hc.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun t => by change m (γ 0,t) = t; rw [γ.source, hl]
      map_one_left := fun t => by change m (γ 1,t) = t; rw [γ.target, hl] }
  have he : F.evalAt y = γ := by ext t; exact hr (γ t)
  have hh := Path.Homotopic.map_trans_evalAt F δ
  rw [he] at hh
  change Path.Homotopic.Quotient.mk (δ.trans γ) = Path.Homotopic.Quotient.mk (γ.trans δ)
  exact Path.Homotopic.Quotient.eq.mpr hh

theorem solvable_loops_of_mul_homeomorph {Z : Type*} [TopologicalSpace Z] (e : Y ≃ₜ Z)
    (m : Y × Y → Y) (hc : Continuous m) (hl : ∀ a, m (y,a) = a) (hr : ∀ a, m (a,y) = a) :
    IsSolvable (FundamentalGroup Z (e y)) := by
  let f := fun p : Z × Z => e (m (e.symm p.1,e.symm p.2))
  have hf : Continuous f := e.continuous.comp (hc.comp
    ((e.symm.continuous.comp continuous_fst).prodMk (e.symm.continuous.comp continuous_snd)))
  apply isSolvable_of_comm
  apply loops_commute_of_mul f hf
  · intro a
    simp only [f, e.symm_apply_apply, hl, e.apply_symm_apply]
  · intro a
    simp only [f, e.symm_apply_apply, hr, e.apply_symm_apply]

end ZilberPink.PathCover
