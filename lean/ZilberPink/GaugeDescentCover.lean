import ZilberPink.AffinePrincipalArithmetic
import ZilberPink.GenericFibers
import ZilberPink.PeriodRationalGeneric

/-!
# A countable locally closed cover of an arithmetic orbit meets the algebraic points
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace GaugeDescent

variable {B : ModelObj} (h : B.M.StableOverAlgebraics) (x : B.X)
    {ι : Type} [Countable ι] (D E : ι → Set B.X)

theorem specialize_cover (hD : ∀ i, IsClosed (D i)) (hE : ∀ i, IsClosed (E i))
    (hc : ∀ σ : ArithmeticAut, ∃ i, h.act σ x ∈ D i \ E i) :
    ∃ (σ : ArithmeticAut) (i : ι) (z : B.X), B.M.AlgebraicPoint z ∧ h.act σ x ∈ D i \ E i ∧ z ∈ D i \ E i := by
  letI := B.M.t1
  letI := B.M.locallyCompactSpace_points
  let Y := h.envelope (ZilberPink.point x)
  have hy := h.envelope_defined (ZilberPink.point x)
  let S := B.M.arithmeticExceptional (Y : Set B.X) ∪ {V ∈ range D | ¬ (Y : Set B.X) ⊆ V}
  have hs : S.Countable := (B.M.arithmeticExceptional_countable _).union ((countable_range D).mono fun _ ht => ht.1)
  obtain ⟨y,hy',hn⟩ := B.M.exists_avoiding_countable Y hs (by
    rintro T (⟨ht,hu⟩|⟨⟨i,rfl⟩,hu⟩)
    · exact ⟨B.M.isClosed_of_described ht,hu⟩
    exact ⟨hD i,hu⟩)

  have hm : B.M.arithmeticClosure {x} = B.M.arithmeticClosure {y} := by
    rw [B.M.arithmeticClosure_singleton_eq hy' (fun ⟨u,hu,hv⟩ => hn ⟨u,.inl hu,hv⟩)]
    exact Subset.antisymm (B.M.subset_arithmeticClosure _) (B.M.arithmeticClosure_minimal hy Subset.rfl)
  obtain ⟨σ,hσ⟩ := h.exists_act_of_closure_eq hm
  obtain ⟨i,hi⟩ := hc σ
  have hh : (Y : Set B.X) ⊆ D i := by
    by_contra he
    exact hn ⟨D i,.inr ⟨mem_range_self _,he⟩,hσ ▸ hi.1⟩
  have hv : ¬ {z ∈ (Y : Set B.X) | B.M.AlgebraicPoint z} ⊆ E i := by
    intro he
    have he' := closure_minimal he (hE i)
    rw [h.closure_algebraicPoints hy] at he'
    exact hi.2 (hσ.symm ▸ he' hy')
  obtain ⟨z,⟨hz,ha⟩,ht⟩ := not_subset.mp hv
  exact ⟨σ,i,z,ha,hi,hh hz,ht⟩

end GaugeDescent
end
end ZilberPink.Coordinates
