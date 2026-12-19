import ZilberPink.AAEDominance
import Mathlib.Data.Fin.Embedding

/-!
# The exact locus of a low-height polynomial graph
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates Separation PrimeChart MvPolynomial
open scoped Topology
noncomputable section

variable {n k : ℕ}

def graphTuple (p : JetRing n) (y : Vec n) : Vec (n+1) := Fin.cons (eval y p) y

def graphEquation (p : JetRing n) : JetRing (n+1) := X 0 - rename Fin.succ p

theorem eval_graphEquation (p : JetRing n) (v : Vec (n+1)) :
    eval v (graphEquation p) = v 0 - eval (Fin.tail v) p := by
  rw [graphEquation,map_sub,eval_X,eval_rename]
  rfl

theorem graph_section (p : JetRing n) (y : Vec n) :
    graphTuple p y ∘ Fin.succEmb n = y := by
  ext i
  change (Fin.cons (eval y p) y : Vec (n+1)) i.succ = y i
  rw [Fin.cons_succ]

theorem eq_graphTuple {p : JetRing n} {v : Vec (n+1)} (hv : eval v (graphEquation p) = 0) :
    v = graphTuple p (Fin.tail v) := by
  rw [eval_graphEquation,sub_eq_zero] at hv
  simp [graphTuple,← hv]

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec n} {q : ℕ → JetRing n}

theorem low_graphEquation (hu : Tendsto u (L : Filter ℕ) atTop) (hq : LowHeight L u q) :
    LowHeight L u (fun a => graphEquation (q a)) := by
  obtain ⟨b,d,h,hb,hd,hh,hp⟩ := hq.rename (Fin.succEmb n)
  have h₁ := subpower_const hu 1
  refine ⟨_,_,_,h₁.max hb,hd,hh.add hu h₁,?_⟩
  filter_upwards [hp] with a ha
  obtain ⟨K,hK,hF,σ,p,hr,ht,hc,he⟩ := ha
  letI := hK
  letI := hF
  refine ⟨K,hK,hF,σ,X 0 - p,hr,(totalDegree_sub _ _).trans (max_le_max (totalDegree_X _).le ht),?_,?_⟩
  · intro e
    have hX : HeightLE ((X (0 : Fin (n+1)) : MvPolynomial _ K).coeff e) 0 := by
      rw [coeff_X']
      split <;> first | exact HeightLE.one _ | exact HeightLE.zero _
    have hy : HeightLE (p.coeff e) (h a) := hc e
    change HeightLE ((X 0 - p).coeff e) (h a + 1)
    simpa only [coeff_sub,sub_eq_add_neg,zero_add] using hX.add hy.neg
  change rename Fin.succ (q a) = _ at he
  rw [graphEquation,he,map_sub,map_X]

theorem graph_locus {P : Spec n} {G : Spec (n+1)} {p : JetRing n} {x : Vec n}
    (hx : x ∈ PrimeChart.locus P) (hp : graphEquation p ∈ G.asIdeal)
    (ho : LocallyOnto Fin.succ (graphTuple p x) G P) :
    ∀ y ∈ PrimeChart.locus P, graphTuple p y ∈ PrimeChart.locus G := by
  intro y hy f hf
  let Q : Fin (n+1) → JetRing n := Fin.cons p X
  let g := bind₁ Q f
  have he (t : Vec n) : eval t g = eval (graphTuple p t) f := by
    have ht : (fun i => eval t (Q i)) = graphTuple p t := by
      ext i
      induction i using Fin.cases <;> simp [graphTuple,Q]
    exact (eval₂Hom_bind₁ (RingHom.id ℂ) t Q f).trans (congrArg (fun v => eval v f) ht)
  rw [← he]
  apply hy
  by_contra hn
  have hl := ho Set.univ univ_mem
  rw [show graphTuple p x ∘ Fin.succ = x from graph_section p x] at hl
  obtain ⟨t,⟨ht,hne⟩,h⟩ := ((frequently_mem_locus_ne P hx hn).and_eventually hl).exists
  obtain ⟨v,_,hv,heq⟩ := h ht
  change Fin.tail v = t at heq
  apply hne
  rw [he,← heq,← eq_graphTuple (hv _ hp)]
  exact hv _ hf

end
end ZilberPink.Precision.Locus
