import ZilberPink.Spectrum.Presentations.Endpoints
import ZilberPink.Spectrum.Presentations.RowQueries
import Mathlib.Order.Filter.Curry

/-!
# Agreement of matrix readings implies agreement of squared distances

Each mesh and threshold uses two fixed expressions. Each
expression needs at most two rational row tests. The error
tends to zero in a nested filter, with the cloud limit inside.
The outer limit needs uniform quadratic tail bounds. See
Appendix A.3 of the manuscript and §H9a of OpenAI, *Adelic
comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter Transport
open scoped Topology
noncomputable section
variable {γ : Type} [Fintype γ] (A : ℕ → Pair γ) (M : ℕ → Mesh)

private abbrev Key := ℕ × ℕ × Bool × ℚ × Bool × Bool

/-- Fix all queries before sampling. The last two bits select
the joined or base expression and its equation or joint rows. -/
def queries (n : ℕ) : Query γ :=
  let (a,m,rev,z,b,e) := (Encodable.decode (α:=Key) n).getD (0,0,false,0,false,false)
  ((A a).term (M m) rev z b).query e

theorem covers_queries (a m : ℕ) (rev : Bool) (z : ℚ) (b e : Bool) :
    ∃ n, queries A M n = ((A a).term (M m) rev z b).query e := by
  refine ⟨Encodable.encode ((a,m,rev,z,b,e) : Key),?_⟩
  simp only [queries,Encodable.encodek,Option.getD_some]

variable {α ι : Type*} (l : Filter ι) {u : Ultrafilter α} (P Q : ι → Panel u γ)

/-- Eventual cloud indices can depend on the outer index and the test. -/
def Agreement := ∀ n, Tendsto (fun p : ι × α =>
    (queries A M n).read ((P p.1).read p.2) (P p.1).R -
      (queries A M n).read ((Q p.1).read p.2) (Q p.1).R) (l.curry (u : Filter α)) (𝓝 0)

variable {l P Q}

private theorem successive {f : ι × α → ℝ} {g : ι → ℝ}
    (h : Tendsto f (l.curry (u : Filter α)) (𝓝 0))
    (hg : ∀ i, Tendsto (fun j => f (i,j)) (u : Filter α) (𝓝 (g i))) : Tendsto g l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hh := eventually_curry_iff.mp (Metric.tendsto_nhds.mp h _ (half_pos he))
  filter_upwards [hh] with i hi
  exact (le_of_tendsto ((hg i).dist tendsto_const_nhds) (hi.mono fun j hj => hj.le)).trans_lt
    (half_lt_self he)

variable {A M} (h : Agreement A M l P Q) {a : ℕ}
include h

theorem Agreement.term (m : ℕ) (rev : Bool) (z : ℚ) (b : Bool) :
    let e := (A a).term (M m) rev z b
    Tendsto (fun p : ι × α => ((P p.1).run e).original p.2 - ((Q p.1).run e).original p.2)
      (l.curry (u : Filter α)) (𝓝 0) := by
  let e := (A a).term (M m) rev z b
  have hh (t) : Tendsto (fun p : ι × α =>
      (e.query t).read ((P p.1).read p.2) (P p.1).R - (e.query t).read ((Q p.1).read p.2) (Q p.1).R)
      (l.curry (u : Filter α)) (𝓝 0) := by
    obtain ⟨n,he⟩ := covers_queries A M a m rev z b t
    rw [← he]
    exact h n
  have hr := ((hh false).const_mul (Fintype.card (e.tree.I ⊕ Unit):ℝ)).sub
    ((hh true).const_mul (Fintype.card e.tree.I:ℝ))
  rw [mul_zero,mul_zero,sub_zero] at hr
  refine hr.congr' (Eventually.of_forall fun p => ?_)
  change _ = ((P p.1).run e).original p.2 - ((Q p.1).run e).original p.2
  rw [Panel.original_queries,Panel.original_queries]
  ring

variable (H : ∀ i, Endpoints (A a) (P i)) (K : ∀ i, Endpoints (A a) (Q i))

theorem Agreement.tests :
    VolumeAgreement l M (fun i => (H i).geometry) (fun i => (K i).geometry) := by
  intro m rev z _
  have ht := (h.term (a:=a) m rev z true).sub (h.term (a:=a) m rev z false)
  rw [sub_zero] at ht
  refine successive ht fun i => ?_
  exact (((H i).threshold (M m) rev z).sub ((K i).threshold (M m) rev z)).congr'
    (Eventually.of_forall fun j => by ring)

/-- Outer tail control on two segments and the pair of their true midpoints. -/
def Tight (l : Filter ι) {E : Pair γ} (Y : ∀ i, Endpoints E (P i)) :=
  (∀ b, SmallTails l (fun i => (Y i).geometry.endpoints b)) ∧
    SmallTails l (fun i => (Y i).geometry.midpoints)

theorem Agreement.distance (hm : Exhausts M) (hp : Tight l H) (hq : Tight l K) :
    Tendsto (fun i => (H i).distance^2 - (K i).distance^2) l (𝓝 0) := by
  have he := ((h.tests H K).midpoints hm hp.1 hq.1).second hp.2 hq.2
  simpa only [Endpoints.second] using he

end
end ZilberPink.Spectrum.Presentation
