import ZilberPink.LowRealRoots

/-!
# Nearby roots of varying low-height equations over one independent base coincide
-/

namespace ZilberPink.Precision.LowReal

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates MvPolynomial
variable {d n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {b : ℕ → Vec d} {x y : ℕ → ℂ}

variable (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hi : IndependentResidue L u g b) (hb : ∀ i, Moderate L u g (fun a => b a i))
include hu hi hb

theorem Root.unique (hx : Root L u b x) (hy : Root L u b y)
    (hm : Moderate L u g x) (hn : Moderate L u g y) (h : Negligible L u g (fun a => x a - y a)) :
    x =ᶠ[(L : Filter ℕ)] y := by
  let j := (Fin.succEmb d).trans (Fin.succEmb (d+1))
  let v : ℕ → Vec (d+2) := fun a => Fin.cons (x a) (Fin.cons (y a) (b a))
  let o : Fin (d+2) := Fin.succ 0
  have h₀ (a) : v a 0 = x a := rfl
  have h₁ (a) : v a o = y a := rfl
  have he (a) : v a ∘ j = b a := funext fun i => by
    change (Fin.cons (x a) (Fin.cons (y a) (b a)) : Vec (d+2)) i.succ.succ = _
    rw [Fin.cons_succ,Fin.cons_succ]
  have hc (i : Fin (d+2)) : i = 0 ∨ i = o ∨ ∃ l, j l = i := by
    refine Fin.cases (Or.inl rfl) (fun a => Or.inr ?_) i
    exact Fin.cases (Or.inl rfl) (fun l => Or.inr ⟨l,rfl⟩) a
  have hm' (i) : Moderate L u g (fun a => v a i) := by
    rcases hc i with rfl | rfl | ⟨l,rfl⟩
    · exact hm
    · exact hn
    exact (hb l).congr (.of_forall fun a => (congrFun (he a) l).symm)
  have hr : Gap L u g v := by
    refine gap hu hm' j (by simpa only [he] using hi) ?_
    simp only [he]
    intro i h
    rcases hc i with rfl | rfl | h'
    · exact hx
    · exact hy
    exact (h h').elim
  let f := fun _ : ℕ => (X (0 : Fin (d+2)) - X o : MvPolynomial (Fin (d+2)) ℂ)
  have hf (a) : eval (v a) (f a) = x a - y a := by dsimp only [f];rw [map_sub,eval_X,eval_X,h₀,h₁]
  have hh := hr f ((lowHeight_X hu.2 _).sub (lowHeight_X hu.2 _) hu.2)
    (h.congr (.of_forall fun a => (hf a).symm))
  exact hh.mono fun a ha => sub_eq_zero.mp ((hf a).symm.trans ha)

theorem Root.real (hx : Root L u b x) (hr : ∀ a, star (b a) = b a)
    (hm : Moderate L u g x) (hz : Negligible L u g (fun a => x a - star (x a))) :
    ∀ᶠ a in (L : Filter ℕ), star (x a) = x a := by
  have hn : Moderate L u g (star x) := hm.of_norm_le (.of_forall fun a => (norm_star (x a)).le)
  exact (hx.unique hu hi hb (hx.conj hi hr) hm hn hz).symm
end
end ZilberPink.Precision.LowReal
