import ZilberPink.AdherenceWindow
import ZilberPink.AdherenceShift

/-!
# Selecting holomorphic roots above a regular chart
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open Weierstrass
namespace VerticalChart
variable {d : ℕ} {S U : Set (Vec d × ℂ)} {I : Type} [Finite I]

open RootElimination

variable {a : Patch S I} (b : Window a U) (L : AttachedChart a.projection 0 b.W)

theorem Window.branches :
    ∀ᶠ t in generic (0 : Vec L.k), ∃ (J : Type) (_ : Fintype J) (f : J → Vec L.k → ℂ),
      (∀ j, AnalyticAt ℂ (f j) t) ∧ Injective (fun j => f j t) ∧
      ∀ᶠ s in 𝓝 t, ∀ z, z ∈ a.roots (L.g s) ↔ ∃ j, f j s = z := by
  classical
  obtain ⟨hc,hr⟩ := b.coeff _ L.lands.self_of_nhds.1.2
  let p := fun s => monicPoly (a.c (L.g s))
  let q := fun i s => lowerPoly (a.r i (L.g s))
  let Q := fun D : Set I => ∀ i, i ∈ D
  let A := fun s => rootSet Q (p s) (fun i => q i s)
  have ha (s) : a.roots (L.g s) = A s := by
    ext z
    simp [FiberPatch.roots,A,Q,p,q]
  have hg := generic_branches (p := p) (q := q)
    (Eventually.of_forall (fun s => monicPoly_degree (a.c (L.g s))))
    (fun i => Eventually.of_forall (fun s => natDegree_lowerPoly_le (a.r i (L.g s))))
    (analytic_monicPoly_coeff (hc.comp L.analytic))
    (fun i => analytic_lowerPoly_coeff ((hr i).comp L.analytic)) Q
  filter_upwards [hg] with t ht
  obtain ⟨f,hf,hi⟩ := ht
  refine ⟨↥(A t),inferInstance,f,fun j => (hf j).1,hi.self_of_nhds.1,?_⟩
  filter_upwards [hi] with s hs z
  rw [ha,show A s = _ from hs.2]
  simp [A]

end VerticalChart
end
end ZilberPink.ComplexGerms
