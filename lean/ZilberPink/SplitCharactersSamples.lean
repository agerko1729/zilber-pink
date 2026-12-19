import ZilberPink.SpreadSubtrace

/-!
# A finite sample for all translates of a separated character

For a group representation with nondegenerate trace pairing,
the character determines all linear relations between its matrices.
A finite character orbit therefore admits simultaneous interpolation.
-/

namespace ZilberPink.Arithmetic

open Set Function

variable {N E : Type} [Group N] {r : ℕ} (V : N →* Square ℂ r)

private theorem sample_transfer (hs : TraceSeparates V) (α β : MulAut N)
    (he : ∀ t, (V (α t)).trace = (V (β t)).trace)
    {k : ℕ} (v : Fin k → N) (a : Fin k → ℂ) (n : N)
    (ha : ∑ j, a j • V (β (v j)) = V (β n)) :
    ∑ j, a j • V (α (v j)) = V (α n) := by
  let S := Submodule.span ℂ (range V)
  have h (x : N) : V x ∈ S := Submodule.subset_span (mem_range_self x)
  apply sub_eq_zero.mp
  apply hs _ (S.sub_mem (S.sum_mem fun j _ => S.smul_mem _ (h _)) (h _))
  intro z
  obtain ⟨x,rfl⟩ := α.surjective z
  have ht := congrArg (fun M : Square ℂ r => (M * V (β x)).trace) ha
  rw [sub_mul,Matrix.trace_sub,sub_eq_zero]
  simpa only [Finset.sum_mul,smul_mul_assoc,Matrix.trace_sum,Matrix.trace_smul,
    ← map_mul V,← map_mul α,← map_mul β,he] using ht

theorem exists_character_samples (hs : TraceSeparates V) (α : E → MulAut N)
    (h : (traceOrbit α (matrixTrace V)).Finite) :
    ∃ (k : ℕ) (v : Fin k → N), ∀ n, ∃ a : Fin k → ℂ,
      ∀ g, ∑ j, a j • V (α g (v j)) = V (α g n) := by
  classical
  let F := traceOrbit α (matrixTrace V)
  letI : Fintype F := h.fintype
  choose u hu using fun p : F => p.property
  let T := fun n (p : F) => V (α (u p) n)
  obtain ⟨Q,hQ,hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (range T)).mp
    (IsNoetherian.noetherian (Submodule.span ℂ (range T)))
  choose w hw using fun p : Q => hQ p.property
  let e := (Fintype.equivFin Q).symm
  let v := w ∘ e
  have hE : range (T ∘ v) = ↑Q := by
    ext t
    constructor
    · rintro ⟨j,rfl⟩
      change T (w (e j)) ∈ Q
      rw [hw]
      exact (e j).property
    · intro ht
      obtain ⟨j,hj⟩ := e.surjective ⟨t,ht⟩
      exact ⟨j,(hw (e j)).trans (congrArg Subtype.val hj)⟩
  refine ⟨_,v,fun n => ?_⟩
  have hn : T n ∈ Submodule.span ℂ (range (T ∘ v)) := by
    rw [hE,← hspan]
    exact Submodule.subset_span (mem_range_self n)
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hn
  refine ⟨a,fun g => ?_⟩
  let p : F := ⟨fun x => (V (α g x)).trace,⟨g,rfl⟩⟩
  apply sample_transfer V hs _ (α (u p)) (fun t => (congrFun (hu p) t).symm)
  simpa only [Finset.sum_apply,Pi.smul_apply,comp_apply] using congrFun ha p

end ZilberPink.Arithmetic
