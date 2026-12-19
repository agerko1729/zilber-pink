import ZilberPink.OrbitLineFibers
import ZilberPink.OrbitPacketsLabels
import ZilberPink.ProjectPacketSheet

/-!
# A transitivity witness above an independent line coordinate
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns LineApprox.LocalPacket.Cluster
variable {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}
    {π : Fin n → Fin q} {b c : ℕ} {E : CoeffField} {P : PrimeChart.Spec q} {C : CoordinateCover π b}

def lineFiber (C : CoordinateCover π b) (k : Fin q) (z : ℂ) : Set (Vec q) :=
  {v ∈ C.total | v k = z}

private theorem value_coord (p : MvPolynomial (Fin (q+1)) E) (k : Fin q) (v : Vec q) :
    Curve.value p (v k) v = MvPolynomial.eval₂ (algebraMap E ℂ) v (MvPolynomial.rename (Fin.cons k id) p) := by
  rw [MvPolynomial.eval₂_rename]
  exact congrArg (fun y => MvPolynomial.eval₂ (algebraMap E ℂ) y p)
    (funext (Fin.cases rfl (fun _ => rfl)))

theorem FineSheet.line_witness (F : N.FineSheet a j R) (hd : dimension N.s = 1) (i : Fin (dimension N.s))
    (hb : Set.MapsTo F.lift (ball (x a ∘ j) R) C.base) (h : C.OverField E P) (hs : F.CoverControl C.base c)
    [NumberField E] (hE : Gaussian.field ≤ E) : Curve.Witness E (lineFiber C (π (j i))) := by
  classical
  let U := ball (x a ∘ j) R
  have hu : U.Nonempty := ⟨_,mem_ball_self F.pos⟩
  have hl (z) (hz : z ∈ U) : ∃ v ∈ Affine.Zeros E P, v ∘ π ∘ j = z := by
    obtain ⟨v,hv,he⟩ := F.label_lifts hb h (F.finite_labels C hb).1.some hz
    exact ⟨v,hv.1,he⟩
  obtain ⟨σ,hσ,hz⟩ := Affine.generic_embedding E P (π ∘ j) hE isOpen_ball hu hl
  let v := σ ∘ Affine.point E P
  have hv : Affine.Generic E P v := Affine.generic_map E P σ hσ
  have hi := Affine.generic_injective E P (π ∘ j) isOpen_ball hu hl hv
  let k := π (j i)
  have hn : v k ≠ 0 := by
    have ht : (MvPolynomial.aeval (v ∘ π ∘ j) : Affine.Poly E (dimension N.s) →ₐ[E] ℂ) (MvPolynomial.X i) ≠ 0 :=
      (map_ne_zero_iff _ hi).mpr (MvPolynomial.X_ne_zero i)
    rwa [MvPolynomial.aeval_X] at ht
  refine ⟨v k,v,hn,fun p => ⟨?_,fun he => he _ _ ⟨h.generic v hv,rfl⟩⟩,fun l => ?_⟩
  · rintro hp t y ⟨hy,rfl⟩
    change Curve.value p (y k) y = 0
    rw [value_coord] at hp ⊢
    exact h.subset hy _ ((hv _).mp hp)
  obtain ⟨S,-,hS⟩ := hs.count h hz
  refine ((S.finite_toSet).image (fun w => w l)).subset ?_
  rintro _ ⟨τ,hτ,ht,rfl⟩
  have he : (τ ∘ v) ∘ π ∘ j = v ∘ π ∘ j := by
    funext l
    have : l = i := Fin.ext (by have := l.isLt; have := i.isLt; omega)
    subst l
    exact ht
  exact ⟨τ ∘ v,hS _ (Affine.Generic.aut E P hv τ hτ) he,rfl⟩

end
end ZilberPink.Precision.Locus.MaximalSystem
