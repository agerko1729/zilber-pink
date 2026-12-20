import ZilberPink.ArithmeticProjector

/-! On the relation chart of an arithmetic tuple, kernels, images and
finite sums of regular families have regular generators. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Filter Module ArithmeticKernel
open scoped Topology
noncomputable section

variable {n d r : ℕ} {x : Vec n} {C : Specialization.Chart x d}

def RegularRange (C : Specialization.Chart x d) (S : Vec d → Submodule ℂ (Vec r)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (A : Vec d → Matrix (Fin r) I ℂ), Regular C A ∧
    ∀ᶠ t in 𝓝 0, (A t).mulVecLin.range = S t

namespace RegularRange

variable {S T : Vec d → Submodule ℂ (Vec r)} {A : Vec d → Mat r}

theorem dim (h : RegularRange C S) : ∀ᶠ t in 𝓝 0, finrank ℂ (S t) = finrank ℂ (S 0) := by
  obtain ⟨I,hI,A,ha,he⟩ := h
  letI := hI
  filter_upwards [ha.rank,he] with t ht hh
  rw [←hh,←he.self_of_nhds]
  exact ht

theorem ker (ha : Regular C A) : RegularRange C (fun t => (A t).mulVecLin.ker) := by
  obtain ⟨B,hB,he⟩ := ha.projector
  exact ⟨Fin r,inferInstance,B,hB,he.mono fun _ h => h.1⟩

theorem map (h : RegularRange C S) (ha : Regular C A) :
    RegularRange C (fun t => (S t).map (A t).mulVecLin) := by
  obtain ⟨I,hI,B,hb,he⟩ := h
  letI := hI
  refine ⟨I,hI,_,ha.mul hb,?_⟩
  filter_upwards [he] with t ht
  rw [mulVecLin_mul,LinearMap.range_comp,ht]

theorem iSup {J : Type} [Fintype J] {U : J → Vec d → Submodule ℂ (Vec r)}
    (h : ∀ j, RegularRange C (U j)) : RegularRange C (fun t => ⨆ j, U j t) := by
  classical
  choose I hI A ha he using h
  letI (j : J) := hI j
  let B : Vec d → Matrix (Fin r) (Σ j, I j) ℂ := fun t i j => A j.1 t i j.2
  refine ⟨_,inferInstance,B,fun i j => ha j.1 i j.2,?_⟩
  filter_upwards [eventually_all.mpr he] with t ht
  have hr : Set.range (B t).col = ⋃ j, Set.range (A j t).col := by
    ext v
    refine ⟨fun ⟨i,hi⟩ => Set.mem_iUnion.mpr ⟨i.1,i.2,hi⟩,fun h => ?_⟩
    obtain ⟨j,i,hi⟩ := Set.mem_iUnion.mp h
    exact ⟨⟨j,i⟩,hi⟩
  rw [range_mulVecLin,hr,Submodule.span_iUnion]
  exact iSup_congr fun j => (range_mulVecLin _).symm.trans (ht j)

theorem bot : RegularRange C (fun _ => (⊥ : Submodule ℂ (Vec r))) := by
  simpa using (iSup (C:=C) (U:=fun (_ : Empty) _ => (⊥ : Submodule ℂ (Vec r))) (fun i => nomatch i))

theorem sup (h : RegularRange C S) (k : RegularRange C T) : RegularRange C (fun t => S t ⊔ T t) := by
  let L := fun i : Bool => cond i S T
  have hu (i : Bool) : RegularRange C (L i) := by cases i <;> assumption
  simpa only [iSup_bool_eq,L,Bool.cond_true,Bool.cond_false] using iSup hu

theorem inf_dim (h : RegularRange C S) (k : RegularRange C T) :
    ∀ᶠ t in 𝓝 0, finrank ℂ ↥(S t ⊓ T t) = finrank ℂ ↥(S 0 ⊓ T 0) := by
  filter_upwards [h.dim,k.dim,(h.sup k).dim] with t ht kt hk
  have h₁ := (S t).finrank_sup_add_finrank_inf_eq (T t)
  have h₂ := (S 0).finrank_sup_add_finrank_inf_eq (T 0)
  rw [ht,kt,hk] at h₁
  exact add_left_cancel (h₁.trans h₂.symm)

end RegularRange
end
end ZilberPink.Coordinates.BoundaryPositivity
