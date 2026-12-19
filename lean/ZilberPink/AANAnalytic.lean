import ZilberPink.AANFlags
import ZilberPink.LocalLattice
import ZilberPink.FlagMatch

/-!
# The equality locus for two holomorphic filtrations
-/

namespace ZilberPink.Coordinates

open Arithmetic Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P Q : ComplexTransport M.Points (Vec r)} {a : Fin r → ℤ}
    {F G : M.Points → ℤ → Set (Vec r)} {f : M.Points → Vec r ≃ₗ[ℂ] Vec r}

def flagAgreement (F G : M.Points → ℤ → Set (Vec r)) (f : M.Points → Vec r ≃ₗ[ℂ] Vec r) :
    Set M.Points := {x | ∀ p, f x '' F x p = G x p}

private theorem agreement_iff (hf : P.Flat Q f) {x y : M.Points} (γ : Path.Homotopic.Quotient x y)
    (B C : Mat r) (hB : ∀ p, P.along γ '' step a B p = F y p)
    (hC : ∀ p, Q.along γ '' step a C p = G y p) :
    y ∈ flagAgreement F G f ↔ ∀ p, step a (LinearMap.toMatrix' (f x).toLinearMap * B) p = step a C p := by
  have he (p : ℤ) : f y '' F y p =
      Q.along γ '' step a (LinearMap.toMatrix' (f x).toLinearMap * B) p := by
    rw [← hB, show step a (_ * B) p = _ from columnSpace_mul _ B _,image_image,image_image]
    apply congrArg (fun g : Vec r → Vec r => g '' step a B p)
    funext v
    rw [LinearMap.toMatrix'_mulVec]
    exact DFunLike.congr_fun (hf γ) v
  change (∀ p, f y '' F y p = G y p) ↔ _
  simp only [he,← hC,(Q.along γ).injective.image_injective.eq_iff]

theorem zerosAt_flagAgreement [IrreducibleSpace X] (hs : M.Smooth) (hf : P.Flat Q f)
    (ha : AnalyticSteps P a F) (hb : AnalyticSteps Q a G)
    {d : ℕ} {g : Vec d → X} (hg : M.Plot g) :
    ComplexGerms.ZerosAt ((M.point ∘ g) ⁻¹' flagAgreement F G f) 0 := by
  classical
  obtain ⟨U,hU,B,hB,he⟩ := ha g hg
  obtain ⟨V,hV,C,hC,hj⟩ := hb g hg
  let x := M.point (g 0)
  let T := LinearMap.toMatrix' (f x).toLinearMap
  have hi : Function.Injective T.mulVec := by
    intro v w h
    simp only [T,LinearMap.toMatrix'_mulVec] at h
    exact (f x).injective h
  have hd : T.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero
  let l := fun ij t => flagMatch a (T * B t) (C t) ij
  have hl := analyticAt_flagMatch a
    (analytic_mul_frame (A := fun _ => T) (fun _ _ => analyticAt_const) hB) hC
  refine ⟨Finset.univ.image l,?_,?_⟩
  · rintro _ hh
    obtain ⟨ij,_,rfl⟩ := Finset.mem_image.mp hh
    exact analyticAt_pi_iff.mp hl ij
  obtain ⟨W,hW,hp⟩ := M.local_paths_in_points isOpen_univ univ_nonempty hs x (U ∩ V) (inter_mem hU hV)
  filter_upwards [he,hj,hg.continuousAt_point hW] with t ht ht' hw
  obtain ⟨γ,hγ⟩ := hp x ⟨mem_of_mem_nhds hW,mem_univ _⟩ (M.point (g t)) ⟨hw,mem_univ _⟩
  simp only [Finset.forall_mem_image,Finset.mem_univ,true_implies]
  change M.point (g t) ∈ flagAgreement F G f ↔ ∀ ij, flagMatch a (T * B t) (C t) ij = 0
  rw [agreement_iff hf (.mk γ) _ _ (ht.2 γ (fun s => (hγ s).1.1)) (ht'.2 γ (fun s => (hγ s).1.2))]
  have hdet : (T * B t).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hd ht.1
  exact (flagMatch_eq_zero a hdet ht'.1).symm.trans funext_iff

end ZilberPink.Coordinates
