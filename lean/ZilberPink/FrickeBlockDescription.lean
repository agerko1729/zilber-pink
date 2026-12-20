import ZilberPink.MDSubspace

/-!
# Small complex blocks stable under algebraic monodromy
-/

namespace ZilberPink.Fuchsian.FrickeBlock

open Coordinates Matrix Set
noncomputable section
variable {r s : ℕ} {G : Set (Mat r)}

/-- A resolution of the identity by projections onto small complex invariant
spaces. In dimension three use orthonormal coordinates for a preserved
complex symmetric form. No rationality or Hodge property is imposed. -/
structure Description (G : Set (Mat r)) where
  n : ℕ
  size : Fin n → ℕ
  E : ∀ i, ComplexEmbedding r (size i)
  small : ∀ i, size i ≤ 3
  sum : ∑ i, (E i).A * (E i).L = 1
  preserves : ∀ i T, T ∈ G → (E i).Preserves T
  orthogonal : ∀ i, size i = 3 → ∀ T ∈ G, ((E i).l T).transpose * (E i).l T = 1

theorem Description.trace_eq (D : Description G) (T : Mat r) :
    T.trace = ∑ i, ((D.E i).l T).trace := by
  conv_lhs => rw [← one_mul T,← D.sum,Finset.sum_mul,Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm,ComplexEmbedding.l_apply]

def Description.representation (D : Description G) {X : Type*} [Group X] (ρ : X →* Mat r)
    (h : ∀ g, ρ g ∈ G) (i : Fin D.n) : X →* Mat (D.size i) where
  toFun g := (D.E i).l (ρ g)
  map_one' := by rw [map_one,ComplexEmbedding.l_one]
  map_mul' g l := by rw [map_mul,ComplexEmbedding.l_mul _ _ (D.preserves i _ (h l))]

private theorem eq_closure {f g : Mat r → ℂ} (hf : FrameRegular f) (hg : FrameRegular g)
    (hd : ∀ A ∈ G, A.det ≠ 0) (he : ∀ A ∈ G, f A = g A) {T : Mat r} (ht : T ∈ frameClosure G) :
    f T = g T := by
  have hu : FrameRegular (fun A : Mat r => f A - g A) := by
    simpa only [sub_eq_add_neg,neg_one_mul] using hf.add ((FrameRegular.const (-1)).mul hg)
  exact sub_eq_zero.mp (hu.zero_of_mem_closure hd (fun A hA => sub_eq_zero.mpr (he A hA)) ht)

private theorem regular (E : ComplexEmbedding r s) (i j : Fin s) :
    FrameRegular (fun A => E.l A i j) :=
  FrameRegular.sum Finset.univ fun k => (FrameRegular.sum Finset.univ fun l =>
    (FrameRegular.const (E.L i l)).mul (FrameRegular.entry l k)).mul (FrameRegular.const (E.A k j))

def Description.extend (D : Description G) (hd : ∀ T ∈ G, T.det ≠ 0) : Description (frameClosure G) where
  n := D.n
  size := D.size
  E := D.E
  small := D.small
  sum := D.sum
  preserves i T ht := by
    let E := D.E i
    apply Matrix.ext
    intro a b
    have hf : FrameRegular (fun A : Mat r => (A * E.A) a b) :=
      FrameRegular.sum Finset.univ fun j => (FrameRegular.entry a j).mul (FrameRegular.const _)
    have hg : FrameRegular (fun A : Mat r => (E.A * E.l A) a b) :=
      FrameRegular.sum Finset.univ fun j => (FrameRegular.const _).mul (regular E j b)
    exact eq_closure hf hg hd (fun A hA => congrFun (congrFun (D.preserves i A hA) a) b) ht
  orthogonal i hi T ht := by
    let E := D.E i
    apply Matrix.ext
    intro a b
    have hf : FrameRegular (fun A : Mat r => ((E.l A).transpose * E.l A) a b) :=
      FrameRegular.sum Finset.univ fun j => (regular E j a).mul (regular E j b)
    exact eq_closure hf (FrameRegular.const _) hd (fun A hA => congrFun (congrFun (D.orthogonal i hi A hA) a) b) ht

end
end ZilberPink.Fuchsian.FrickeBlock
