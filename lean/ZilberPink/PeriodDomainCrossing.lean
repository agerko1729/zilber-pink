import ZilberPink.FiniteTurnEquation
import ZilberPink.LocalInertiaBoundary
import ZilberPink.PeriodProductFace

/-!
# Exact normal crossings on the locus of finite local monodromy
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

open ProjectiveModel

variable {U : Set X} [IrreducibleSpace U] {ho : IsOpen U} {V : Variation (M.restrictOpen ho) r}
    {hs : (M.restrictOpen ho).Smooth} {z : U} {hΓ : V.monodromyGroup z ≤ Γ}

theorem Variation.PartialPeriodExtension.exactCrossing (E : V.PartialPeriodExtension hs hΓ)
    (hl : V.DomainLevel hs z Γ) (hb : M.CoordinateBoundary U) :
    M.ExactCrossing (M.point ⁻¹' E.B) := by
  classical
  apply ExactCrossing.of_transverse
  intro x hx
  obtain ⟨d,A,hA⟩ := hb x (fun h => hx (E.subset h))
  obtain ⟨I,hI⟩ := E.exists_face_equation hl A.plot hA
  let e := Fintype.equivFin ↥I
  let L : Vec d →L[ℂ] Vec (Fintype.card I) := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (e.symm i).val
  refine ⟨_,_,A,L,L.analyticAt _,L.map_zero,?_,?_⟩
  · rw [L.fderiv]
    intro v
    refine ⟨fun i => if h : i ∈ I then v (e ⟨i,h⟩) else 0,?_⟩
    funext j
    change (if h : (e.symm j).val ∈ I then v (e ⟨_,h⟩) else 0) = _
    rw [dif_pos (e.symm j).property,e.apply_symm_apply]
  filter_upwards [hI] with t ht
  change M.point (A.g t) ∈ E.B ↔ ∀ i, t (e.symm i).val ≠ 0
  rw [ht]
  exact ⟨fun h i => h _ (e.symm i).property,fun h i hi => by simpa using h (e ⟨i,hi⟩)⟩

theorem Variation.exactCrossing_finiteMonodromy [IrreducibleSpace X]
    (V : Variation (M.restrictOpen ho) r) (hs : (M.restrictOpen ho).Smooth)
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ) (hb : M.CoordinateBoundary U) :
    M.ExactCrossing {x | V.FiniteMonodromyAt x} := by
  obtain ⟨E⟩ := V.exists_partialPeriodExtension hs hΓ hl hb
  have he : M.point ⁻¹' E.B = {x | V.FiniteMonodromyAt x} :=
    Set.ext fun x => E.mem_iff_finiteMonodromyAt hl hb x
  rw [← he]
  exact E.exactCrossing hl hb

end
end ZilberPink.Coordinates
