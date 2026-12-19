import ZilberPink.ATEntries
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix

/-!
# Pulling back the matrix closure to an overgroup

Testing both the action and its inverse makes the
preimage a subgroup. It is closed for a continuous
matrix representation over a topological field.
-/

namespace ZilberPink.Arithmetic

open Set MvPolynomial

variable {r : ℕ} {K Γ : Type*} [Field K] [Group Γ] {N : Subgroup Γ}

theorem inClosure_iff_entries {S : Set (Square K r)} {A : Square K r} :
    InClosure K S A ↔ ∀ p : MvPolynomial (Fin (r*r)) K, (∀ T ∈ S, eval (entries T) p = 0) →
      eval (entries A) p = 0 := by
  refine ⟨fun h p hp => h _ entry p hp, fun h d v p hp => ?_⟩
  obtain ⟨q,hq,_⟩ := exists_entry_test v p
  exact (hq A).symm.trans (h q fun T hT => (hq T).trans (hp T hT))

variable (σ : N →* Square K r) (ρ : Γ →* Square K r)

theorem inClosure_range (n : N) : InClosure K (range σ) (σ n) := fun _ _ _ h => h _ (mem_range_self n)

theorem inClosure_mul {A B : Square K r} (ha : InClosure K (range σ) A)
    (hb : InClosure K (range σ) B) : InClosure K (range σ) (A * B) := by
  intro d v p hp
  refine ha d (fun i => (v i).comp (LinearMap.mulRight K B)) p ?_
  rintro _ ⟨a, rfl⟩
  refine hb d (fun i => (v i).comp (LinearMap.mulLeft K (σ a))) p ?_
  rintro _ ⟨b, rfl⟩
  exact hp _ ⟨a*b, map_mul σ a b⟩

def closureSubgroup : Subgroup Γ where
  carrier := {g | InClosure K (range σ) (ρ g) ∧ InClosure K (range σ) (ρ g⁻¹)}
  one_mem' := by
    have h : InClosure K (range σ) 1 := (map_one σ) ▸ inClosure_range σ 1
    simpa only [mem_setOf_eq, inv_one, map_one, and_self] using h
  mul_mem' ha hb := by
    simp only [mem_setOf_eq, mul_inv_rev, map_mul]
    exact ⟨inClosure_mul σ ha.1 hb.1, inClosure_mul σ hb.2 ha.2⟩
  inv_mem' ha := by simpa only [mem_setOf_eq, inv_inv] using And.symm ha

theorem le_closureSubgroup (h : ∀ n : N, ρ n = σ n) : N ≤ closureSubgroup σ ρ := by
  intro a ha
  have he (n : N) : InClosure K (range σ) (ρ n) := by rw [h]; exact inClosure_range σ n
  exact ⟨he ⟨a,ha⟩, he ⟨a⁻¹,N.inv_mem ha⟩⟩

theorem finiteIndex_of_coset_bound (H : Subgroup Γ) (k : ℕ)
    (h : ∀ a : Fin k → Γ, ∃ i j, i ≠ j ∧ (a i)⁻¹ * a j ∈ H) : H.FiniteIndex := by
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  rcases finite_or_infinite (Γ ⧸ H) with hf | hi
  · exact hf
  haveI := hi
  let f := Infinite.natEmbedding (Γ ⧸ H)
  obtain ⟨i,j,hij,he⟩ := h (fun i => (f i.val).out)
  apply False.elim
  apply hij
  apply Fin.ext
  apply f.injective
  exact (Quotient.out_eq _).symm.trans ((QuotientGroup.eq.mpr he).trans (Quotient.out_eq _))

variable [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]

theorem isClosed_inClosure (S : Set (Square K r)) : IsClosed {A | InClosure K S A} := by
  simp only [inClosure_iff_entries, setOf_forall]
  refine isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_eq (p.continuous_eval.comp ?_) continuous_const
  exact continuous_pi fun i => (continuous_apply _).comp (continuous_apply _)

theorem isClosed_closureSubgroup [TopologicalSpace Γ] [IsTopologicalGroup Γ] (hc : Continuous ρ) :
    IsClosed (closureSubgroup σ ρ : Set Γ) :=
  ((isClosed_inClosure (range σ)).preimage hc).inter
    ((isClosed_inClosure (range σ)).preimage (hc.comp continuous_inv))

end ZilberPink.Arithmetic
