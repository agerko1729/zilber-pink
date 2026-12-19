import ZilberPink.YASetup
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

/-!
# Extending dyadic systems to the profinite completion

The group of invertible dyadic matrices is compact and totally
disconnected. The universal property of the profinite completion
therefore extends every dyadic representation of the ordinary words.
-/

namespace ZilberPink.Trace
open Matrix ProfiniteGrp
noncomputable section

variable (W : Type) [Group W]

abbrev Completion := ProfiniteCompletion.completion (GrpCat.of W)

def eta : W →* Completion W := (ProfiniteCompletion.eta (GrpCat.of W)).hom

theorem dense_eta : DenseRange (eta W) := ProfiniteCompletion.denseRange _

variable {W} {D : Type} [Fintype D] [DecidableEq D]

private theorem disconnected_units : TotallyDisconnectedSpace (Matrix D D ℤ_[2])ˣ := by
  refine ⟨fun S _ hS x hx y hy => ?_⟩
  apply Units.ext
  ext i j
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  let f := fun u : (Matrix D D ℤ_[2])ˣ => red n ((u : Matrix D D ℤ_[2]) i j)
  have hf : Continuous f := (continuous_red n).comp (Units.continuous_val.matrix_elem i j)
  exact (hS.image f hf.continuousOn).subsingleton (Set.mem_image_of_mem _ hx)
    (Set.mem_image_of_mem _ hy)

theorem exists_completed (X : Pointed W D ℤ_[2]) :
    ∃ Y : Pointed (Completion W) D ℤ_[2], Continuous Y.P ∧
      Y.P.comp (eta W) = X.P ∧ Y.row = X.row := by
  haveI : CompactSpace (Matrix D D ℤ_[2]) := inferInstanceAs (CompactSpace (D → D → ℤ_[2]))
  haveI := disconnected_units (D := D)
  let P := ProfiniteGrp.of (Matrix D D ℤ_[2])ˣ
  let ρ := GrpCat.ofHom X.P.toHomUnits
  let L := ProfiniteCompletion.lift (P := P) ρ
  let R := (Units.coeHom (Matrix D D ℤ_[2])).comp L.hom.toMonoidHom
  have hR : Continuous R := Units.continuous_val.comp L.hom.continuous_toFun
  refine ⟨⟨R, X.row⟩, hR, ?_, rfl⟩
  apply MonoidHom.ext
  intro w
  have he := ProfiniteCompletion.lift_eta (P := P) ρ
  have hw : L.hom (eta W w) = X.P.toHomUnits w := congrArg (fun f => f.hom w) he
  exact congrArg (fun u : (Matrix D D ℤ_[2])ˣ => (u : Matrix D D ℤ_[2])) hw

variable {H T Γ : Type*} [Fintype T] [Group Γ]

/-- For the actual profinite completion, every normalized system of
ordinary words gives a state with exactly the original tuple. -/
theorem Markings.exists_state (M : Markings W (Completion W) H D T Γ) (hι : M.ι = eta W)
    (X : Pointed W D ℤ_[2]) (hX : Normalized X M.e M.w M.b) :
    ∃ x : M.State, M.ordinary x = X := by
  obtain ⟨Y,hc,hP,hr⟩ := exists_completed X
  rw [← hι] at hP
  have hp (a : T) : Y.P ((M.ι ∘ M.w) a) = X.P (M.w a) := DFunLike.congr_fun hP _
  have hN : Normalized Y M.e (M.ι ∘ M.w) M.b := by
    intro j k
    simp_rw [hp]
    exact hX j k
  exact ⟨⟨Y,hc,hN⟩,pointed_ext hP hr⟩

end
end ZilberPink.Trace
