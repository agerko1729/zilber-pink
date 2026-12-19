import ZilberPink.CornerStepBlocks
import ZilberPink.CornerStepFaces

/-! # Adapting a tower basis also to one Hodge step -/

namespace ZilberPink.Coordinates.JointCusp

open Filtered Module Matrix WeightEstimate NormedSpace Corner

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} {N : Fin k → Mat r} {M B : Mat r} {D : Chains M}
    {S : FaceSystem N} {T : List (Finset (Fin k))}
    {b : Basis (Fin r) ℂ (Vec r)} {m : Fin r → Finset (Fin k) → ℤ}

theorem Corner.project_basis (b : Basis (Fin r) ℂ (Vec r)) (P : Module.End ℂ (Vec r))
    (hP : ∀ v, P (P v) = P v) :
    ∃ (c : Basis (Fin r) ℂ (Vec r)) (s : Finset (Fin r)), (∀ i, c i = P (b i) ∨ c i = b i - P (b i)) ∧ P.range = block c s := by
  classical
  let A (i : Fin r) : Set (Vec r) := {P (b i), b i - P (b i)}
  have hs (i) : b i ∈ Submodule.span ℂ (A i) := by
    let U := Submodule.span ℂ (A i)
    have hf : P (b i) ∈ U := Submodule.subset_span (by simp [A])
    have hg : b i - P (b i) ∈ U := Submodule.subset_span (by simp [A])
    simpa only [sub_add_cancel] using U.add_mem hg hf
  obtain ⟨c,hc⟩ := select_basis b A hs
  let s := Finset.univ.filter fun i => P (c i) = c i
  refine ⟨c,s,hc,?_⟩
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [← c.sum_repr x,map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rcases hc i with he|he
    · have hi : P (c i) = c i := by rw [he,hP]
      rw [hi]
      exact column_block c s (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    rw [show c i = _ from he,map_sub,hP,sub_self]
    exact Submodule.zero_mem _
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨c i,(Finset.mem_filter.mp i.property).2⟩

theorem FaceSystem.Adapted.projection (hb : S.Adapted T b m) (P : Module.End ℂ (Vec r))
    (hP : ∀ v, P (P v) = P v)
    (hL : ∀ I ∈ T, ∀ j, Set.MapsTo P ((S.chains I).level j) ((S.chains I).level j)) :
    ∃ c s, S.Adapted T c m ∧ P.range = block c s := by
  obtain ⟨c,s,hc,he⟩ := project_basis b P hP
  refine ⟨c,s,fun I hI => (hb I hI).change (S.chains I).level_mono (fun i => ?_),he⟩
  have hf := (hb I hI).column i
  have hg := hL I hI _ hf
  rcases hc i with he|he
  · rw [he];exact hg
  rw [he];exact Submodule.sub_mem _ hf hg

theorem Grading.exists_step_basis (h : Grading D w a B N) (hb : S.Adapted T b m) (p : ℤ) :
    ∃ c s, S.Adapted T c m ∧ stepSpace a B p = block c s := by
  let E := h.lim.mixed
  let A := {i : ℤ × ℤ | p ≤ i.2}
  have he : stepSpace a B p = (E.cut A).range := by
    change E.F p = _
    rw [E.F_eq]
    exact le_antisymm (fun x hx => ⟨x,E.cut_id hx⟩) (by rintro _ ⟨x,rfl⟩;exact E.cut_mem _ _)
  rw [he]
  exact hb.projection (E.cut A) (fun x => E.cut_id (E.cut_mem _ _))
    (fun I _ j => (h.morphism_face I).cut_level A (S.chains I) j)

theorem Pencils.exists_step_basis (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N)
    (hF : Unwinds a H N F) (hb : S.Adapted T b m) (p : ℤ) :
    ∃ c s, S.Adapted T c m ∧ stepSpace a (F 0) p = block c s := by
  obtain ⟨D⟩ := exists_chains (hn.rational_ray 1) (nilpotent_generator hn.commute hn.nilp _)
  exact (h.grading hn hF (fun _ => zero_lt_one) D).exists_step_basis hb p

end ZilberPink.Coordinates.JointCusp
