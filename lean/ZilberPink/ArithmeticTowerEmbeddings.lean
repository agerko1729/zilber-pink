import ZilberPink.ArithmeticLevelKernel
import ZilberPink.ArithmeticTowerUniform
import ZilberPink.RiemannTowerConjugate

/-!
# One set of marked covering equations works at every embedding over the initial field
-/

/-!
## How a change of packet transforms the reduced geometric kernel
-/

namespace ZilberPink.Trace.Markings

open Function Set Filter
open scoped Topology
noncomputable section

variable {W F H D T Γ : Type} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
    [Fintype D] [DecidableEq D] [Fintype T] (M : Markings W F H D T Γ) (x : M.State) (m : ℕ)

theorem moved_matrices (g : M.kernel) (a : F) :
    M.finiteMatrices (g • x) m a = (reduceUnit (red m) (M.change g x))⁻¹ *
      M.finiteMatrices x m ((M.α g.val).symm a) * reduceUnit (red m) (M.change g x) := by
  apply Units.ext
  change (M.level m (g • x)).P a = _
  rw [M.level_smul]
  have he : M.subst g a = (M.α g.val).symm a := by
    change M.α g.val⁻¹ a = _
    rw [map_inv]
    rfl
  change _ * (M.level m x).P (M.subst g a) * _ = _
  rw [he]
  rfl

theorem moved_kernel (g : M.kernel) (a : F) :
    M.finiteMatrices (g • x) m a = 1 ↔ M.finiteMatrices x m ((M.α g.val).symm a) = 1 := by
  rw [M.moved_matrices]
  let C := reduceUnit (red m) (M.change g x)
  change C⁻¹ * _ * C = 1 ↔ _
  rw [← eq_mul_inv_iff_mul_eq,one_mul,inv_mul_eq_iff_eq_mul,mul_inv_cancel]

end
end ZilberPink.Trace.Markings

/-!
## Conjugate packet covers realize the Galois translates of the marking
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CurveProjection.Arithmetic

open RiemannCover ZilberPink.Arithmetic Trace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

variable {W H D T : Type} [Group W] [Fintype D] [DecidableEq D] [Fintype T]
    (N : Markings W (M.LoopCompletion x) H D T (hG.galoisGroup hx))
    (hα : N.α = hG.galoisAction hx) {v : N.State} {m : ℕ}
    (L : G.planeModel.Tower (M.point x)) (hL : L.Realizes (N.finiteMatrices v m))

include hα hL in
omit [IrreducibleSpace X] in
theorem move_kernel_cover (g : N.kernel) (σ : baseAut (G.planePoint x))
    (hσ : Extends σ.val (hG.inclusion hx g.val)) (h : Model.PointedFixed (G.planeMark x) σ)
    {Q : Model P L.d} (e : L.N.Conjugate σ.val Q) :
    (L.move h e).Realizes (N.finiteMatrices (g • v) m) := by
  let β := hG.galoisAction hx g.val
  have he (a : M.LoopCompletion x) :
      G.planeCompletion x (β a) = profiniteAction _ σ (G.planeCompletion x a) := by
    rw [← galoisAction_eq hG.punctures (hG.planePoint_algebraic hx) g.val.val σ hσ]
    exact hG.galoisAction_val hx g.val a
  have ht := L.move_realizes h e hL β he
  intro a
  have hh := N.moved_kernel v m g a
  rw [hα] at hh
  exact (ht a).trans hh.symm

end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates

/-! ## Compatibility across embeddings -/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CurveProjection.Arithmetic

open RiemannCover ZilberPink.Arithmetic Trace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

/-- Conjugate the very same presentation at either packet. The new loop test
    uses the Galois translate, including its change of basis. -/
theorem packet_cover_embeddings :
    ∃ B : IntermediateField ℚ Kbar, FiniteDimensional ℚ B ∧
      ∀ (E : IntermediateField ℚ Kbar), B ≤ E →
      ∀ (U T : Finset (M.Loops x)) (d : ℕ)
        (N : Markings (M.Loops x) (M.LoopCompletion x) U (Fin d) T (hG.galoisGroup hx))
        (p : E.fixingSubgroup →* N.kernel), N.α = hG.galoisAction hx →
        (∀ g, hG.inclusion hx (p g).val = g.val) →
      ∀ (v : N.State) (m : ℕ) (A : N.PacketField p v m),
        ∃ L : G.planeModel.Tower (M.point x), L.Realizes (N.finiteMatrices v m) ∧
          Model.Defined A.K L.u ∧ Model.Defined (M := Model.of L.A.joint) A.K L.u ∧
          ∀ (g : E.fixingSubgroup) (σ : baseAut (G.planePoint x)), Extends σ.val g.val →
            ∃ (h : Model.PointedFixed (G.planeMark x) σ) (Q : Model P L.d) (e : L.N.Conjugate σ.val Q),
              (Model.of L.A.joint).Conjugate σ.val (Model.of (L.move h e).A.joint) ∧
                (L.move h e).Realizes (N.finiteMatrices (p g • v) m) := by
  obtain ⟨B,hB,h⟩ := hG.exists_marked_field hx
  refine ⟨B,hB,fun E hE U T d N p ha hp v m A => ?_⟩
  obtain ⟨L,hL,hD,hJ⟩ := hG.packet_kernel_cover hx N p ha hp A (h A.K (hE.trans A.base))
  have he : E.fixingSubgroup ≤ RiemannCover.galoisGroup (G.planePoint x) := by
    intro g hg
    have ht : (p ⟨g,hg⟩).val.val.val = g := hp ⟨g,hg⟩
    exact ht ▸ (p ⟨g,hg⟩).val.val.property
  refine ⟨L,hL,hD,hJ,fun g σ hs => ?_⟩
  have ht := (h E hE he).pointed σ ⟨σ.property,_,g.property,hs⟩
  obtain ⟨Q,e⟩ := L.N.hasConjugates σ.val σ.property.2
  refine ⟨ht,Q,e,L.conjugate_joint ht e,hG.move_kernel_cover hx N ha L hL (p g) σ ?_ ht e⟩
  rwa [hp]

end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates
