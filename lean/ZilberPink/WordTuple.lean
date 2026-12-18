import ZilberPink.BoundedMatrixWord
import ZilberPink.MatrixProductGroup

/-!
# The graph of an ordered product of rational groups

Record the individual matrices and their product. The product
equations are polynomial and the group equations are polynomial
away from the determinant hypersurfaces.
-/

namespace ZilberPink.Coordinates.MatrixWords

open Set

variable {r n : ℕ} {ι : Type}

theorem mem_word_iff_tuple (G : ι → Set (Mat r)) (l : List ι) (B : Mat r) :
    B ∈ word G l ↔ ∃ T : Fin l.length → Mat r,
      (∀ i, T i ∈ G (l.get i)) ∧ (List.ofFn T).prod = B := by
  induction l generalizing B with
  | nil =>
    simp only [word, mem_singleton_iff]
    exact ⟨fun h => ⟨Fin.elim0, fun i => i.elim0, by simp [h]⟩,
      fun ⟨_, _, h⟩ => by simpa using h.symm⟩
  | cons j l ih =>
    constructor
    · rintro ⟨A, hA, B, hB, rfl⟩
      obtain ⟨T, hT, rfl⟩ := (ih B).mp hB
      refine ⟨Fin.cons A T, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun k => ?_) i
        · simpa using hA
        · simpa using hT k
      · simp
    · rintro ⟨T, hT, rfl⟩
      refine ⟨T 0, hT 0, _, (ih _).mpr ⟨Fin.tail T, fun k => hT k.succ, rfl⟩, ?_⟩
      rw [List.ofFn_succ, List.prod_cons]
      rfl

namespace ProductGraph

abbrev Index (r n : ℕ) := (Fin n × (Fin r × Fin r)) ⊕ (Fin r × Fin r)

/-- Store all factors and the matrix product in affine coordinates. -/
def graph {R : Type} [CommRing R] (T : Fin n → Matrix (Fin r) (Fin r) R) : Index r n → R :=
  Sum.elim (fun p => T p.1 p.2.1 p.2.2) (fun p => (List.ofFn T).prod p.1 p.2)

def factors {R : Type} (v : Index r n → R) (i : Fin n) : Matrix (Fin r) (Fin r) R :=
  fun s t => v (.inl (i, s, t))

def result {R : Type} (v : Index r n → R) : Matrix (Fin r) (Fin r) R :=
  fun s t => v (.inr (s, t))

def locus (G : Fin n → Set (Mat r)) : Set (Index r n → ℂ) :=
  graph '' {T | ∀ i, T i ∈ G i}

theorem graph_map {R S : Type} [CommRing R] [CommRing S] (h : R →+* S)
    (T : Fin n → Matrix (Fin r) (Fin r) R) :
    h ∘ graph T = graph (fun i => (T i).map h) := by
  have he : h.mapMatrix (List.ofFn T).prod = (List.ofFn (fun i => (T i).map h)).prod := by
    rw [map_list_prod, List.map_ofFn]
    rfl
  funext i
  rcases i with p | p
  · rfl
  · exact congrFun (congrFun he p.1) p.2

end ProductGraph
end ZilberPink.Coordinates.MatrixWords
