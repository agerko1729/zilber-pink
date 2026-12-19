import ZilberPink.LoopProjectionCover
import ZilberPink.PeriodRationalImageTest

/-!
# A constructible graph recording all lifts through the finite projection
-/

namespace ZilberPink.Coordinates.LoopProjection

open Function Set Filter
open scoped Topology
noncomputable section

open ProjectiveModel MvPolynomial
variable {X : Type} [TopologicalSpace X]
    {n d k : ℕ} {M : ProjectiveModel X n} (G : M.CoverProjection d)

open AffineTest

def left (u : Vec (k+n)) := u ∘ Fin.castAdd n
def right (u : Vec (k+n)) := u ∘ Fin.natAdd k

variable (S : Set (Vec k)) (f : Fin d → Fin k)

def graph : Set (Vec (k+n)) :=
  {z | left z ∈ S ∧ (∀ t ∈ G.relations, eval (right z) t = 0) ∧
    ∀ i, eval (right z) (G.equations i) = (left z ∘ f) i}

theorem graph_test (hS : Test S) : Test (graph G S f) := by
  classical
  obtain ⟨F,hF⟩ := finite_nonzero_tests (Subtype.val : G.relations → PrimeChart.Pol n)
  have hp (p : PrimeChart.Pol n) : Expression (fun z : Vec (k+n) => eval (right z) p) :=
    Expression.polynomial (fun i => Expression.proj (Fin.natAdd k i)) p
  have ht : Test {z : Vec (k+n) | ∀ i : F, eval (right z) i.val.val = 0} :=
    Test.forall' fun i => Test.eq (hp _) (Expression.const 0)
  have he : Test {z : Vec (k+n) | ∀ t ∈ G.relations, eval (right z) t = 0} := by
    convert ht using 1
    ext v
    constructor
    · exact fun h i => h _ i.val.property
    intro h p hp
    by_contra hn
    obtain ⟨j,hj,hne⟩ := hF (right v) ⟨p,hp⟩ hn
    exact hne (h ⟨j,hj⟩)
  exact (hS.preimage (fun i => Expression.proj (Fin.castAdd n i))).inter
    (he.inter (Test.forall' fun i => Test.eq (hp _) (Expression.proj (Fin.castAdd n (f i)))))

end
end ZilberPink.Coordinates.LoopProjection
