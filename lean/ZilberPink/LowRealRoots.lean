import ZilberPink.AASRepresentative
import ZilberPink.AAZRing
import ZilberPink.ZLTests

/-!
# Exact low-height algebraic dependence over an independent sequence
-/

namespace ZilberPink.Precision.LowReal

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates MvPolynomial
variable {d n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {b : ℕ → Vec d} {x y : ℕ → ℂ}

theorem conjugate {p : ℕ → MvPolynomial (Fin d) ℂ} (h : LowHeight L u p) :
    LowHeight L u (fun a => (p a).map (starRingEnd ℂ)) := by
  obtain ⟨D,t,r,hD,ht,hr,h⟩ := h
  refine ⟨D,t,r,hD,ht,hr,?_⟩
  filter_upwards [h] with a ha
  obtain ⟨K,i,j,σ,q,hk,hq,hc,he⟩ := ha
  letI := i
  letI := j
  exact ⟨K,i,j,(starRingEnd ℂ).comp σ,q,hk,hq,hc,by rw [he,MvPolynomial.map_map]⟩

def Root (L : Ultrafilter ℕ) (u : ℕ → ℕ) (b : ℕ → Vec d) (x : ℕ → ℂ) : Prop :=
  ∃ f : ℕ → MvPolynomial (Fin (d+1)) ℂ, LowHeight L u f ∧
    ∀ᶠ a in (L : Filter ℕ), specializeHead (f a) (b a) ≠ 0 ∧ eval (Fin.cons (x a) (b a)) (f a) = 0

theorem Root.conj (h : Root L u b x) (hi : IndependentResidue L u g b)
    (hr : ∀ a, star (b a) = b a) : Root L u b (star x) := by
  obtain ⟨f,hf,h⟩ := h
  let p := fun a => (f a).map (starRingEnd ℂ)
  have hp : LowHeight L u p := conjugate hf
  have hn : ∀ᶠ a in (L : Filter ℕ), p a ≠ 0 := by
    filter_upwards [h] with a ha he
    apply ha.1
    have hz : f a = 0 := map_injective (starRingEnd ℂ) (starRingEnd ℂ).injective (he.trans (map_zero _).symm)
    simp [specializeHead,hz]
  refine ⟨p,hp,?_⟩
  filter_upwards [hi.specialize_ne hp hn,h] with a hn hh
  refine ⟨hn,?_⟩
  have hv : Fin.cons ((star x) a) (b a) = (starRingEnd ℂ) ∘ Fin.cons (x a) (b a) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact (congrFun (hr a) j).symm
  dsimp only [p]
  rw [hv,eval_map,←eval₂_comp,hh.2,map_zero]

theorem gap {v : ℕ → Vec n} (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => v a i)) (j : Fin d ↪ Fin n)
    (hi : IndependentResidue L u g (fun a => v a ∘ j))
    (he : ∀ i ∉ range j, Root L u (fun a => v a ∘ j) (fun a => v a i)) : Gap L u g v := by
  obtain ⟨N⟩ := Locus.exists_maximalSystem hu.2 v
  let k := Fin.castLEEmb (N.dimension_le_of_relations hu.2 j he)
  exact N.gap_of_independent hu hm (k.trans j) (hi.select k)
end
end ZilberPink.Precision.LowReal
