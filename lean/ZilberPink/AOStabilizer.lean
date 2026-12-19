import ZilberPink.ATTest
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Instances.Matrix

/-!
# Stabilizing a trace on a normal subgroup

Finite orbit gives a finite-index overgroup with invariant
character. Continuity of the character makes it open.
-/

namespace ZilberPink.Arithmetic

open Set

variable {B G K Γ : Type*} [Group G] [Group Γ] {N : Subgroup Γ} [N.Normal]

def traceOrbit (α : B → MulAut G) (χ : G → K) : Set (G → K) :=
  range fun b g => χ (α b g)

private abbrev traceAction (N : Subgroup Γ) [N.Normal] (K : Type*) : MulAction Γ (N → K) where
  smul g χ n := χ (conj N g⁻¹ n)
  one_smul χ := by
    funext n
    change χ (conj N (1 : Γ)⁻¹ n) = χ n
    rw [inv_one, map_one]
    rfl
  mul_smul g h χ := by
    funext n
    change χ (conj N (g * h)⁻¹ n) = χ (conj N h⁻¹ (conj N g⁻¹ n))
    rw [mul_inv_rev, map_mul]
    rfl

def traceStabilizer (χ : N → K) : Subgroup Γ :=
  letI := traceAction N K
  MulAction.stabilizer Γ χ

@[simp] theorem mem_traceStabilizer {χ : N → K} {g : Γ} :
    g ∈ traceStabilizer χ ↔ ∀ n, χ (conj N g n) = χ n := by
  rw [← Subgroup.inv_mem_iff]
  change (fun n => χ (conj N g⁻¹⁻¹ n)) = χ ↔ _
  rw [inv_inv, funext_iff]

theorem finiteIndex_traceStabilizer {χ : N → K} (h : (traceOrbit (conj N) χ).Finite) :
    (traceStabilizer χ).FiniteIndex := by
  letI := traceAction N K
  have hf : (MulAction.orbit Γ χ).Finite := h.subset (by rintro _ ⟨g, rfl⟩; exact ⟨g⁻¹, rfl⟩)
  change (MulAction.stabilizer Γ χ).FiniteIndex
  rw [Subgroup.finiteIndex_iff, MulAction.index_stabilizer]
  exact ((ncard_pos hf).mpr ⟨χ, MulAction.mem_orbit_self χ⟩).ne'

theorem traceOrbit_finite_of_le {χ : N → K} {H : Subgroup Γ} (hf : H.FiniteIndex)
    (hs : H ≤ traceStabilizer χ) : (traceOrbit (conj N) χ).Finite := by
  letI := traceAction N K
  haveI := hf
  have he : (MulAction.stabilizer Γ χ).FiniteIndex := Subgroup.finiteIndex_of_le hs
  rw [Subgroup.finiteIndex_iff, MulAction.index_stabilizer] at he
  refine (finite_of_ncard_ne_zero he).subset ?_
  rintro _ ⟨g, rfl⟩
  refine ⟨g⁻¹, ?_⟩
  change (fun n => χ (conj N g⁻¹⁻¹ n)) = _
  rw [inv_inv]

theorem isOpen_traceStabilizer [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace K] [T2Space K]
    {χ : N → K} (h : (traceOrbit (conj N) χ).Finite) (hc : Continuous χ) :
    IsOpen (traceStabilizer χ : Set Γ) := by
  haveI := finiteIndex_traceStabilizer h
  apply Subgroup.isOpen_of_isClosed_of_finiteIndex
  have he : (traceStabilizer χ : Set Γ) = ⋂ n, {g | χ (conj N g n) = χ n} := by
    ext g
    simp
  rw [he]
  refine isClosed_iInter fun n => isClosed_eq (hc.comp ?_) continuous_const
  exact ((continuous_id.mul continuous_const).mul continuous_id.inv).subtype_mk _

variable [Field K] {r : ℕ} (σ : N →* Square K r)

def matrixTrace (σ : G →* Square K r) (n : G) : K := (σ n).trace

theorem le_traceStabilizer : N ≤ traceStabilizer (matrixTrace σ) := by
  intro g hg
  let u : N := ⟨g, hg⟩
  refine mem_traceStabilizer.mpr fun n => ?_
  have he : conj N g n = u * n * u⁻¹ := Subtype.ext (MulAut.conjNormal_apply _ _)
  unfold matrixTrace
  rw [he, map_mul, map_mul, Matrix.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem exists_trace_overgroup (h : (traceOrbit (conj N) (matrixTrace σ)).Finite) :
    ∃ H : Subgroup Γ, N ≤ H ∧ H.FiniteIndex ∧ ∀ g ∈ H, ∀ n, (σ (conj N g n)).trace = (σ n).trace :=
  ⟨traceStabilizer (matrixTrace σ), le_traceStabilizer σ, finiteIndex_traceStabilizer h,
    fun _ hg => mem_traceStabilizer.mp hg⟩

theorem exists_open_trace_overgroup [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [TopologicalSpace K] [T2Space K] [ContinuousAdd K] (hc : Continuous σ)
    (h : (traceOrbit (conj N) (matrixTrace σ)).Finite) :
    ∃ H : Subgroup Γ, N ≤ H ∧ H.FiniteIndex ∧ IsOpen (H : Set Γ) ∧
      ∀ g ∈ H, ∀ n, (σ (conj N g n)).trace = (σ n).trace :=
  ⟨traceStabilizer (matrixTrace σ), le_traceStabilizer σ, finiteIndex_traceStabilizer h,
    isOpen_traceStabilizer h hc.matrix_trace, fun _ hg => mem_traceStabilizer.mp hg⟩

end ZilberPink.Arithmetic
