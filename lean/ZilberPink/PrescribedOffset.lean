import ZilberPink.PrescribedKernel
import ZilberPink.ParallelPlate

/-!
# Presenting any prescribed good parallel slice
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {F : M.CoverProjection (d+1)} {A : ParallelSlices F.p} (D : F.ParallelField A)
    (a : A.offsets)
open MvPolynomial PrimeChart.ArithmeticProjection Separation
open RiemannCover GaloisPacket LevelReturn Module
namespace ParallelField

def fiberEquations : Finset (Pol (n+1)) :=
  insert (F.shift A 0) (D.D ∪ Finset.univ.image (fun i : Fin d => F.shift A i.succ - C (a.val i)))

theorem fiberEquations_iff (v : Vec (n+1)) :
    (∀ p ∈ D.fiberEquations a, eval v p = 0) ↔
      eval v (F.shift A 0) = 0 ∧ (∀ p ∈ D.D, eval v p = 0) ∧ F.offsetMap A v = a.val := by
  simp only [fiberEquations,Finset.forall_mem_insert,Finset.forall_mem_union,Finset.forall_mem_image,
    Finset.mem_univ,forall_const,map_sub,eval_C,sub_eq_zero,funext_iff,offsetMap]

variable [IrreducibleSpace X] {hM : M.StableOverAlgebraics} (hF : F.Arithmetic hM)
local instance prescribedOffsetSpace : IrreducibleSpace (F.slice (A.line a)) := F.irreducible_slice _

def curveAt (J : CoeffField) [NumberField J] (hE : D.E ≤ J) (ha : ∀ i, a.val i ∈ J) : PrescribedCurve n where
  X := F.slice (A.line a)
  M := F.model (A.line a)
  P := (A.line a).P
  G := F.curve (A.line a)
  arithmetic := hF.curve (A.arithmetic_line a fun i =>
    (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) (⟨_,ha i⟩ : J)).algHom J.val)
  J := J
  eqs := D.fiberEquations a
  pole := F.pole
  denom := fun e => hE (D.pole e)
  coeff := by
    intro p hp e
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hE (D.shift _ _)
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hE (D.coeff _ hp _)
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    rw [coeff_sub]
    apply J.sub_mem (hE (D.shift _ _))
    rw [coeff_C]
    split
    · exact ha i
    · exact J.zero_mem
  range_eq := by
    intro v
    rw [D.fiberEquations_iff,F.range_slice A a]
    constructor
    · rintro ⟨hv,he⟩
      obtain ⟨hn,hd⟩ := (D.equations v).mp hv
      have h₀ := ((F.position_iff A v).mp hv).2.1
      exact ⟨(F.pole_iff A a v h₀ he).mp hn,h₀,hd,he⟩
    rintro ⟨ht,h₀,hd,he⟩
    exact ⟨(D.equations v).mpr ⟨(F.pole_iff A a v h₀ he).mpr ht,hd⟩,he⟩
  open_eq := by
    intro v hv
    obtain ⟨h₀,_,he⟩ := (D.fiberEquations_iff a v).mp hv
    exact (F.pole_iff A a v h₀ he).symm

theorem curveAt_bound : ∃ m, ∀ (a : A.offsets) (J : CoeffField) [NumberField J]
    (hE : D.E ≤ J) (ha : ∀ i, a.val i ∈ J), (D.curveAt a hF J hE ha).complexity ≤ m := by
  let b := A.offsets_nonempty.to_subtype.some
  let w := (A.line b).inc (A.line b).w
  refine ⟨max A.f.natDegree (F.proj ⁻¹' {w}).ncard,fun a J _ hE ha => max_le_max (punctures_card a) ?_⟩
  let L := A.line a
  let u := L.w
  have h : ((F.down L) ⁻¹' {u}).ncard ≤ (F.proj ⁻¹' {L.inc u}).ncard := by
    rw [← (F.embedding L).injective.injOn.ncard_image]
    apply ncard_le_ncard _ (F.finite _)
    rintro _ ⟨v,hv,rfl⟩
    exact (F.square L v).trans (congrArg L.inc hv)
  haveI : PathConnectedSpace {u : Vec (d+1) // eval u F.p ≠ 0} :=
    isPathConnected_iff_pathConnectedSpace.mp (pathConnected_polynomial w.property)
  let γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (L.inc u) w)
  have hc : (F.proj ⁻¹' {L.inc u}).ncard = (F.proj ⁻¹' {w}).ncard :=
    Nat.card_congr (Equiv.ofBijective _ (F.cover.monodromy_bijective γ))
  exact ((F.curve L).planeModel.S.size u).2.symm.le.trans (h.trans_eq hc)

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
