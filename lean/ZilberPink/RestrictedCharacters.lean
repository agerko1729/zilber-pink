import ZilberPink.ATTest
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Characters on invariant subspaces of a fixed family of matrices

Only finitely many characters occur in a fixed dimension.
The trace on each matrix is a sum of roots of its
characteristic polynomial. Finitely many matrices span
the family, and the characters extend linearly to the span.
-/

namespace ZilberPink.Arithmetic

open Set Function
noncomputable section

variable {r s : ℕ} {G N : Type*}

private theorem finite_sums (T : Finset ℂ) (k : ℕ) :
    {z | ∃ t : Multiset ℂ, t.card = k ∧ (∀ x ∈ t, x ∈ T) ∧ t.sum = z}.Finite := by
  induction k with
  | zero =>
    refine (finite_singleton 0).subset ?_
    rintro _ ⟨t,h,_,rfl⟩
    rw [Multiset.card_eq_zero.mp h]
    rfl
  | succ k ih =>
    refine (T.finite_toSet.image2 (· + ·) ih).subset ?_
    rintro _ ⟨t,h,ht,rfl⟩
    induction t using Multiset.induction_on with
    | empty => simp at h
    | cons a t _ =>
      refine ⟨a,ht _ (Multiset.mem_cons_self _ _),t.sum,⟨t,?_,?_,rfl⟩,Multiset.sum_cons .. |>.symm⟩
      · simpa only [Multiset.card_cons,Nat.succ.injEq] using h
      exact fun x hx => ht x (Multiset.mem_cons_of_mem hx)

private theorem finite_restricted_trace (A : Square ℂ r) (B : G → Square ℂ s)
    (X : G → Matrix (Fin r) (Fin s) ℂ) (hi : ∀ g, Injective (X g).mulVec)
    (he : ∀ g, A * X g = X g * B g) : (range fun g => (B g).trace).Finite := by
  classical
  refine (finite_sums A.charpoly.roots.toFinset s).subset ?_
  rintro _ ⟨g,rfl⟩
  refine ⟨(B g).charpoly.roots,?_,?_,(Matrix.trace_eq_sum_roots_charpoly _).symm⟩
  · rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  intro x hx
  have hb : Module.End.HasEigenvalue (B g).mulVecLin x := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_mulVecLin]
    exact Polynomial.isRoot_of_mem_roots hx
  obtain ⟨v,hv⟩ := hb.exists_hasEigenvector
  have ha : Module.End.HasEigenvalue A.mulVecLin x := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := (X g).mulVec v)
      ⟨Module.End.mem_eigenspace_iff.mpr ?_,?_⟩
    · have hh : (B g).mulVec v = x • v := hv.apply_eq_smul
      change A.mulVec ((X g).mulVec v) = _
      rw [Matrix.mulVec_mulVec,he,← Matrix.mulVec_mulVec,hh,Matrix.mulVec_smul]
    intro hh
    exact hv.2 (hi g (hh.trans (Matrix.mulVec_zero _).symm))
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_mulVecLin] at ha
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr ha)

theorem finite_restricted_characters (A : N → Square ℂ r) (B : G → N → Square ℂ s)
    (X : G → Matrix (Fin r) (Fin s) ℂ) (hi : ∀ g, Injective (X g).mulVec)
    (he : ∀ g n, A n * X g = X g * B g n) : (range fun g n => (B g n).trace).Finite := by
  classical
  have hh (g : G) : ∃ L : Square ℂ r →ₗ[ℂ] ℂ, ∀ n, L (A n) = (B g n).trace := by
    obtain ⟨U,hU⟩ := (X g).mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hi g))
    let P := LinearMap.toMatrix' U
    have hp : P * X g = 1 := by
      apply Matrix.ext_iff_mulVec.mpr
      intro v
      rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec,show P = LinearMap.toMatrix' U from rfl,
        LinearMap.toMatrix'_mulVec]
      exact LinearMap.congr_fun hU v
    let L : Square ℂ r →ₗ[ℂ] ℂ :=
      { toFun := fun T => (P * T * X g).trace
        map_add' := fun _ _ => by rw [Matrix.mul_add,Matrix.add_mul,Matrix.trace_add]
        map_smul' := fun _ _ => by rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul]; rfl }
    refine ⟨L,fun n => ?_⟩
    change (P * A n * X g).trace = _
    rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,hp,Matrix.one_mul]
  choose L hL using hh
  obtain ⟨F,hF,hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (range A)).mp
    (IsNoetherian.noetherian (Submodule.span ℂ (range A)))
  choose v hv using fun a : F => hF a.property
  let p := fun χ : N → ℂ => χ ∘ v
  let Y := range fun g n => (B g n).trace
  have hf : (p '' Y).Finite := by
    refine (Set.Finite.pi' (fun a : F =>
      finite_restricted_trace (A (v a)) (fun g => B g (v a)) X hi (fun g => he g _))).subset ?_
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩ a
    exact mem_range_self g
  apply hf.of_finite_image
  rintro _ ⟨g,rfl⟩ _ ⟨h,rfl⟩ ht
  have h' : Submodule.span ℂ (range A) ≤ (L g - L h).ker := by
    rw [hs,Submodule.span_le]
    intro a ha
    change L g a - L h a = 0
    rw [← show A (v ⟨a,ha⟩) = a from hv ⟨a,ha⟩,hL,hL]
    exact sub_eq_zero.mpr (congrFun ht ⟨a,ha⟩)
  funext n
  have hn : L g (A n) - L h (A n) = 0 := h' (Submodule.subset_span (mem_range_self n))
  simpa only [hL] using sub_eq_zero.mp hn

end
end ZilberPink.Arithmetic
