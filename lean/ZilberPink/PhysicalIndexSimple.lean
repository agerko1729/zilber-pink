import ZilberPink.PhysicalIndexFlat
import ZilberPink.PhysicalIndexKernel

/-!
# Irreducibility upgrades a horizontal comparison to an isomorphism

The reverse side of the comparison need not have
a given integral structure, or even a variation.
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Coordinates AffineLine PlaneFlag
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {d : Fin r → ℤ} {A B F : ℂ → Mat r}
    {V : Variation (model P) r} (C : Realization V A) {z : Space P}

def Nonzero (P : Finset ℂ) (F : ℂ → Mat r) : Prop := ∃ (x : Space P) (v : Vec r), (F (coord x)).mulVec v ≠ 0

theorem nonzero_evaluation {Q : PolMat r} (h : Q ≠ 0) : Nonzero P (evaluate Q) := by
  by_contra! hf
  apply h
  apply Matrix.ext
  intro i j
  apply Polynomial.eq_of_infinite_eval_eq
  apply P.finite_toSet.infinite_compl.mono
  intro t ht
  have he : (evaluate Q t).mulVec (Pi.single j 1) = 0 :=
    not_ne_iff.mp (fun hv => hf ⟨of t ht,Pi.single j 1,hv⟩)
  rw [mulVec_single_one] at he
  exact (congrFun he i).trans Polynomial.eval_zero.symm

include C

theorem det_forward (hi : Scott.Irreducible (V.piMatrices ((model P).point z)))
    (h : Horizontal P A B F) (hb : ∀ t ∉ P, AnalyticAt ℂ B t) (hf : Nonzero P F) : ∀ t ∉ P, (F t).det ≠ 0 := by
  rcases (flat_kernel C h hb).all_or_none z hi with he|he
  · intro t ht
    let x := of t ht
    have hk : Function.Injective (F t * C.C x t).mulVec := LinearMap.ker_eq_bot.mp (he x)
    have hd := ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hk)).ne_zero
    rw [det_mul] at hd
    exact left_ne_zero_of_mul hd
  obtain ⟨x,v,hv⟩ := hf
  obtain ⟨u,rfl⟩ := mul_surjective (C.det x) v
  have hu : u ∈ kernel C F x := by rw [he]; exact Submodule.mem_top
  rw [mulVec_mulVec] at hv
  exact (hv hu).elim

theorem det_reverse (hi : Scott.Irreducible (V.piMatrices ((model P).point z)))
    (h : Horizontal P B A F) (hb : ∀ t ∉ P, AnalyticAt ℂ B t) (hf : Nonzero P F) : ∀ t ∉ P, (F t).det ≠ 0 := by
  rcases (flat_image C h hb).all_or_none z hi with he|he
  · obtain ⟨x,v,hv⟩ := hf
    obtain ⟨u,hu⟩ := mul_surjective (C.det x) ((F (coord x)).mulVec v)
    have hk : u ∈ image C F x := ⟨v,hu.symm⟩
    rw [he] at hk
    rw [show u = 0 from hk,mulVec_zero] at hu
    exact (hv hu.symm).elim
  intro t ht
  let x := of t ht
  have hk : Function.Surjective (F t).mulVec := by
    intro v
    obtain ⟨u,rfl⟩ := mul_surjective (C.det x) v
    have hh : u ∈ image C F x := by rw [he]; exact Submodule.mem_top
    exact hh
  exact ((isUnit_iff_isUnit_det _).mp (mulVec_surjective_iff_isUnit.mp hk)).ne_zero

theorem exists_horizontal {N M : PolMat r} (hi : Scott.Irreducible (V.piMatrices ((model P).point z)))
    (hn : Infinitesimal.Profile d (P.card-1) N) (hm : Infinitesimal.Profile d (P.card-1) M)
    (ha : Infinitesimal.Clears P 1 N A) (hb : Infinitesimal.Clears P 1 M B)
    (hc : cost P d N M < 2*(r*r)) : ∃ F, Horizontal P A B F ∧ ∀ t ∉ P, (F t).det ≠ 0 := by
  have hu : ∀ t ∉ P, AnalyticAt ℂ B t :=
    (show DifferentiableOn ℂ B (P : Set ℂ)ᶜ from fun _ ht =>
      (hb.differentiable ht).differentiableWithinAt).analyticOnNhd P.finite_toSet.isClosed.isOpen_compl
  rcases witness_of_positive hn hm ha hb hc with ⟨Q,_,hQ,hF⟩|⟨Q,_,hQ,hF⟩
  · exact ⟨_,hF,det_forward C hi hF hu (nonzero_evaluation hQ)⟩
  have hd := det_reverse C hi hF hu (nonzero_evaluation hQ)
  exact ⟨_,hF.inverse hd,fun t ht => ((evaluate Q t).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr (hd t ht))).ne_zero⟩

end
end ZilberPink.Fuchsian.Physical
