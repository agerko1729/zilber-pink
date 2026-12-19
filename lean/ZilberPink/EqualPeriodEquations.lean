import ZilberPink.SPModel
import ZilberPink.ConeEquations
import ZilberPink.ConeOperations

/-!
# Uniform homogeneous equations for the fibers of a closed relation

Specialize the first homogeneous coordinate vector in the
Segre equations. This substitution preserves homogeneity
and gives a single bound on the degrees in the second factor.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open MvPolynomial Set

variable {T X : Type} [TopologicalSpace T] [TopologicalSpace X] {m n : ℕ}
    (N : ProjectiveModel T m) (M : ProjectiveModel X n)

def DegreeCut (M : ProjectiveModel X n) (b : ℕ) (S : Set X) : Prop :=
  ∃ F : Finset (MvPolynomial (Fin n) ℂ), (∀ p ∈ F, ∃ d ≤ b, p.IsHomogeneous d) ∧
    ∀ y, y ∈ S ↔ ∀ p ∈ F, eval (M.rep y) p = 0

theorem exists_degreeCut {S : Set X} (h : IsClosed S) : ∃ b, M.DegreeCut b S := by
  obtain ⟨C,hC,he⟩ := (M.closed_iff S).mp h
  obtain ⟨F,hF,hf⟩ := (hC.union AlgebraicCone.origin).exists_homogeneous_equations (Or.inr rfl)
  refine ⟨F.sup totalDegree,F,fun p hp => ?_,fun y => ?_⟩
  · obtain ⟨hn,d,_,hd⟩ := hF p hp
    exact ⟨d,(hd.totalDegree hn) ▸ Finset.le_sup (f := totalDegree) hp,hd⟩
  rw [he]
  change M.rep y ∈ C ↔ M.rep y ∈ {x | ∀ p ∈ F, eval x p = 0}
  rw [← hf,mem_union,mem_singleton_iff,or_iff_left (M.nonzero y)]

theorem DegreeCut.isClosed {M : ProjectiveModel X n} {b : ℕ} {S : Set X}
    (h : M.DegreeCut b S) : IsClosed S := by
  obtain ⟨F,hF,he⟩ := h
  let C := {z | ∀ p ∈ F, eval z p = 0}
  refine (M.closed_iff S).mpr ⟨C,⟨⟨↑F,rfl⟩,?_⟩,Set.ext he⟩
  intro z hz a _ p hp
  obtain ⟨d,_,hd⟩ := hF p hp
  rw [Chow.eval_smul_of_homogeneous hd,hz p hp,mul_zero]

theorem DegreeCut.inter {M : ProjectiveModel X n} {b c : ℕ} {S R : Set X}
    (h : M.DegreeCut b S) (h' : M.DegreeCut c R) : M.DegreeCut (max b c) (S ∩ R) := by
  classical
  obtain ⟨F,hF,he⟩ := h
  obtain ⟨G,hG,hg⟩ := h'
  refine ⟨F ∪ G,fun p hp => ?_,fun y => ?_⟩
  · rcases Finset.mem_union.mp hp with hp|hp
    · obtain ⟨d,hd,he⟩ := hF p hp
      exact ⟨d,hd.trans (le_max_left ..),he⟩
    obtain ⟨d,hd,he⟩ := hG p hp
    exact ⟨d,hd.trans (le_max_right ..),he⟩
  rw [mem_inter_iff,he,hg,Finset.forall_mem_union]

theorem degreeCut_univ (b : ℕ) : M.DegreeCut b univ := ⟨∅,by simp,by simp⟩

theorem degreeCut_empty (b : ℕ) : M.DegreeCut b ∅ := by
  refine ⟨{1},?_,by simp⟩
  simpa only [Finset.mem_singleton,forall_eq] using
    (show ∃ d ≤ b, (1 : MvPolynomial (Fin n) ℂ).IsHomogeneous d from ⟨0,Nat.zero_le _,isHomogeneous_one ..⟩)

theorem degreeCut_fibers {S : Set (N.Product M)} (h : IsClosed S) :
    ∃ b, ∀ x : T, M.DegreeCut b {y | Product.mk x y ∈ S} := by
  classical
  obtain ⟨b,F,hF,he⟩ := (N.segre M).exists_degreeCut h
  refine ⟨b,fun x => ?_⟩
  let u : Fin (m*n) → MvPolynomial (Fin n) ℂ :=
    fun k => C (N.rep x (finProdFinEquiv.symm k).1) * MvPolynomial.X (finProdFinEquiv.symm k).2
  have hu (k) : (u k).IsHomogeneous 1 := isHomogeneous_C_mul_X ..
  have hv (y : X) (p : MvPolynomial (Fin (m*n)) ℂ) :
      eval (M.rep y) (aeval u p) = eval ((N.segre M).rep (Product.mk x y)) p := by
    change aeval (M.rep y) (bind₁ u p) = aeval (Segre.tensor (N.rep x) (M.rep y)) p
    rw [aeval_bind₁]
    have hq : (fun i => aeval (M.rep y) (u i)) = Segre.tensor (N.rep x) (M.rep y) := by
      ext k
      simp only [u,map_mul,aeval_C,aeval_X,Algebra.algebraMap_self,RingHom.id_apply,Segre.tensor]
    rw [hq]
  refine ⟨F.image (aeval u),?_,fun y => ?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨d,hd,hp⟩ := hF p hp
    exact ⟨d,hd,by simpa only [one_mul] using hp.aeval u hu⟩
  simpa only [mem_setOf_eq,Finset.forall_mem_image,hv] using he (Product.mk x y)

end ZilberPink.Coordinates.ProjectiveModel
