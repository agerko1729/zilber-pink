import ZilberPink.SplitTraceOrbit

/-! Profinite conjugation preserves a finite multiset of ordinary conjugacy classes. -/

namespace ZilberPink.MeridianOrbit

open Set Filter Function Arithmetic Trace
open scoped Topology
noncomputable section

variable {G T B : Type} [Group G] [Group T] [Group B] {n : ℕ}

/-- Individual conjugators are allowed, with one permutation common to the list. -/
def Reorders (u : MulAut G) (c : Fin n → G) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ j, ∃ g : G, u (c j) = g * c (e j) * g⁻¹

variable {i : G →* T} {p : T →* B} {s : B →* T} (S : SplitExact i p s) {c : Fin n → G}

theorem reorders_total (h : ∀ b, Reorders (S.conjugation (s b)) c) (g : T) :
    Reorders (S.conjugation g) c := by
  let y := s (p g)
  obtain ⟨e,he⟩ := h (p g)
  have hk : g * y⁻¹ ∈ p.ker := by
    change p (g * (s (p g))⁻¹) = 1
    rw [map_mul,map_inv,S.split,mul_inv_cancel]
  obtain ⟨t,ht⟩ := S.exact_range.ge hk
  refine ⟨e,fun j => ?_⟩
  obtain ⟨a,ha⟩ := he j
  have hh : S.conjugation g (c j) = t * S.conjugation y (c j) * t⁻¹ := by
    apply S.faithful
    rw [map_mul,map_mul,map_inv,ht,S.conjugation_val,S.conjugation_val]
    group
  exact ⟨t*a,by rw [hh,ha];group⟩

theorem reorders_completed (hf : Group.FG G) (h : ∀ b, Reorders (S.conjugation (s b)) c) (g : Completion T) :
    Reorders ((S.completed hf).conjugation g) (eta G ∘ c) := by
  let α := (S.completed hf).conjugation
  let E := fun e : Equiv.Perm (Fin n) => ⋂ j, (fun b => α b (eta G (c j))) ⁻¹'
    range (fun v : Completion G => v * eta G (c (e j)) * v⁻¹)
  have hc (e) : IsClosed (E e) := by
    refine isClosed_iInter fun j => ?_
    have he : Continuous (fun b : Completion T => α b (eta G (c j))) :=
      ((S.completed hf).continuous_action (completedMap_continuous i)).comp
        (f := fun b : Completion T => (b,eta G (c j))) (continuous_id.prodMk continuous_const)
    exact (isCompact_range ((continuous_id.mul continuous_const).mul continuous_id.inv)).isClosed.preimage he
  have hu : range (eta T) ⊆ ⋃ e, E e := by
    rintro _ ⟨u,rfl⟩
    obtain ⟨e,he⟩ := reorders_total S h u
    refine mem_iUnion.mpr ⟨e,mem_iInter.mpr fun j => ?_⟩
    obtain ⟨v,hv⟩ := he j
    refine ⟨eta G v,?_⟩
    change eta G v * eta G (c (e j)) * (eta G v)⁻¹ = (S.completed hf).conjugation (eta T u) (eta G (c j))
    rw [S.conjugation_eta hf,hv,map_mul,map_mul,map_inv]
  obtain ⟨e,he⟩ := mem_iUnion.mp (closure_minimal hu (isClosed_iUnion_of_finite hc) (dense_eta T g))
  refine ⟨e,fun j => ?_⟩
  obtain ⟨v,hv⟩ := mem_iInter.mp he j
  exact ⟨v,hv.symm⟩

end
end ZilberPink.MeridianOrbit
